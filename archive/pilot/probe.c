// one-bit reachability experiment on macOS arm64
// clang -o3 -fblocks probe.c -o probe && ./probe 1 check
#include <dispatch/dispatch.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <assert.h>

enum { N=64, CELLS=N*N, SITES=3072, TIMES=192, MIN_AGE=65, PATTERNS=1<<15 };
typedef unsigned char byte;
typedef unsigned __int128 Word;
static int sites[SITES], tap[15], winner[PATTERNS];
static byte fwd[16], back[16], now[CELLS];
static uint16_t outcome[TIMES*SITES];

static double seconds(void){
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC,&ts);
    return ts.tv_sec+ts.tv_nsec*1e-9;
}

// alternate the tiling on every tick. wrap around both edges.
static void scalar(byte *g, int phase, const byte *lut){
    for(int y=phase;y<N;y+=2) for(int x=phase;x<N;x+=2){
        int i=y*N+x, j=y*N+((x+1)%N), k=(i+N)%CELLS, l=(j+N)%CELLS;
        int b=lut[g[i]+2*g[j]+4*g[k]+8*g[l]];
        g[i]=b&1; g[j]=(b>>1)&1; g[k]=(b>>2)&1; g[l]=b>>3;
    }
}

static int readout(const byte *g){
    int v=0;
    for(int i=0;i<15;i++) v=2*v+g[tap[i]];
    return v;
}

static int independent(int id, int verbose){
    byte g[CELLS]; memcpy(g,now,CELLS);
    int dt=MIN_AGE+id/SITES, site=sites[id%SITES];
    for(int i=1;i<=dt;i++) scalar(g, i&1, back);
    g[site]^=1;
    for(int i=dt;i>=1;i--) scalar(g, i&1, fwd);
    if(verbose){
        int diff=0;
        for(int i=0;i<CELLS;i++) diff+=g[i]!=now[i];
        printf("A: change x=%d y=%d at t=-%d; final differences=%d\n",site%N,site/N,dt,diff);
        for(int i=0;i<15;i++){
            printf("%s",g[tap[i]]?"##":"..");
            if(i%3==2) puts("");
        }
    }
    return readout(g);
}

#ifndef CHECK_ONLY
static inline void step(Word *g, int phase){
    for(int y=phase;y<N;y+=2){
        Word *top=g+N*y, *bot=g+N*((y+1)%N);
        if(phase){
            Word a=top[63], b=top[0], c=bot[63], d=bot[0];
            Word p=a^b^c^d;
            a^=p; b^=p; c^=p; d^=p;
            a^=b&c; d^=a|b; b^=c&d; c^=d|a;
            top[63]=a; top[0]=b; bot[63]=c; bot[0]=d;
        }
        Word *t=top+phase, *u=bot+phase;
        int count=N/2-phase;
        // one bit per hypothetical world in the 128-bit neon register.
        __asm__ volatile (
          "1: ldp q1,q0,[%0]\n"
          "ldp q3,q2,[%1]\n"
          "eor v4.16b,v0.16b,v1.16b\n"
          "eor v5.16b,v2.16b,v3.16b\n"
          "eor v0.16b,v0.16b,v5.16b\n"
          "eor v1.16b,v1.16b,v5.16b\n"
          "eor v2.16b,v2.16b,v4.16b\n"
          "eor v3.16b,v3.16b,v4.16b\n"
          "and v6.16b,v1.16b,v2.16b\n"
          "eor v0.16b,v0.16b,v6.16b\n"
          "orr v6.16b,v0.16b,v1.16b\n"
          "eor v3.16b,v3.16b,v6.16b\n"
          "and v6.16b,v2.16b,v3.16b\n"
          "eor v1.16b,v1.16b,v6.16b\n"
          "orr v6.16b,v3.16b,v0.16b\n"
          "eor v2.16b,v2.16b,v6.16b\n"
          "stp q0,q1,[%0],#32\n"
          "stp q2,q3,[%1],#32\n"
          "subs %w2,%w2,#1\n"
          "b.ne 1b\n"
          : "+&r"(t),"+&r"(u),"+&r"(count) : :
          "v0","v1","v2","v3","v4","v5","v6","cc","memory");
    }
}
#else
static void step(Word *g,int phase){ (void)g; (void)phase; }
#endif

static void search(int index){
    byte g[CELLS]; memcpy(g,now,CELLS);
    int dt=index+MIN_AGE;
    for(int i=1;i<=dt;i++) scalar(g,i&1,back);
    Word w[CELLS];
    for(int base=0;base<SITES;base+=128){
        for(int i=0;i<CELLS;i++) w[i]=-(Word)g[i];
        for(int r=0;r<128;r++) w[sites[base+r]]^=(Word)1<<r;
        for(int i=dt;i>=1;i--) step(w,i&1);
        for(int r=0;r<128;r++){
            int v=0;
            for(int i=0;i<15;i++) v=2*v+(int)((w[tap[i]]>>r)&1);
            outcome[index*SITES+base+r]=v;
        }
    }
}

int main(int argc,char **argv){
    unsigned seed=argc>1?(unsigned)strtoul(argv[1],NULL,10):1, state=seed;
    int seen=0, idx=0;
    for(int i=0;i<16;i++){
        int a=i&1, b=(i>>1)&1, c=(i>>2)&1, d=i>>3;
        int p=a^b^c^d;
        a^=p; b^=p; c^=p; d^=p;
        a^=b&c; d^=a|b; b^=c&d; c^=d|a;
        int j=a+2*b+4*c+8*d;
        fwd[i]=j; back[j]=i; seen|=1<<j;
    }
    assert(seen==65535);
    for(int i=0;i<CELLS;i++){
        state=1664525u*state+1013904223u;
        now[i]=state>>31;
        int x=i%N, y=i/N;
        if(x<16||x>=48||y<16||y>=48) sites[idx++]=i;
    }
    assert(idx==SITES);
    for(int i=0;i<15;i++) tap[i]=(30+i/3)*N+(31+i%3);
    byte g[CELLS]; memcpy(g,now,CELLS);
    for(int i=1;i<=256;i++) scalar(g,i&1,back);
    for(int i=256;i;i--) scalar(g,i&1,fwd);
    assert(!memcmp(g,now,CELLS));
    for(int parity=0;parity<2;parity++){
        Word w[CELLS];
        for(int i=0;i<CELLS;i++) w[i]=-(Word)g[i];
        scalar(g,parity,fwd); step(w,parity);
        for(int i=0;i<CELLS;i++) assert(w[i]==-(Word)g[i]);
    }
    double start=seconds();
    dispatch_apply(TIMES,DISPATCH_APPLY_AUTO,^(size_t index){ search((int)index); });
    memset(winner,-1,sizeof winner);
    int reached=0;
    for(int i=0;i<TIMES*SITES;i++) if(winner[outcome[i]]==-1){
        winner[outcome[i]]=i; reached++;
    }
    printf("seed %u: %d of %d targets from %d attempts in %.1f ms. Original=%04x\n",
        seed,reached,PATTERNS,TIMES*SITES,1000*(seconds()-start),readout(now));
    int letter=0b010101111101101;
    if(winner[letter]>=0) assert(independent(winner[letter],1)==letter);
    if(argc>2){
        dispatch_apply(PATTERNS,DISPATCH_APPLY_AUTO,^(size_t shape){
            if(winner[shape]>=0) assert(independent(winner[shape],0)==(int)shape);
        });
        printf("scalar replay passed for all %d witnesses\n",reached);
    }
}
