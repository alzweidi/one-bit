// one-bit reachability experiment on macOS arm64
// see README.md for build commands and data format.
#include <dispatch/dispatch.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <assert.h>

#ifndef EDGE
#define EDGE 64
#endif
#ifndef AGE
#define AGE 65
#endif
#ifndef LEN
#define LEN 192
#endif
enum { N=EDGE, CELLS=N*N, SITES=3*CELLS/4, TIMES=LEN, MIN_AGE=AGE };
typedef unsigned char byte;
typedef unsigned __int128 Wide;
#ifdef VECTOR
typedef uint64_t Word __attribute__((vector_size(16)));
#else
typedef Wide Word;
#endif
static int sites[SITES], tap[25];
static byte fwd[16], back[16], now[CELLS];
static uint32_t outcome[TIMES*SITES];
static int lookup[CELLS], skipped[TIMES];
static unsigned char forwards[16][4];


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


#ifdef VECTOR

static inline void step(Word *g, int phase){
    for(int y=phase;y<N;y+=2){
        Word *top=g+N*y, *bot=g+N*((y+1)%N);
        if(phase){
            Word a=top[N-1], b=top[0], c=bot[N-1], d=bot[0];
            Word p=a^b^c^d;
            a^=p; b^=p; c^=p; d^=p;
            a^=b&c; d^=a|b; b^=c&d; c^=d|a;
            top[N-1]=a; top[0]=b; bot[N-1]=c; bot[0]=d;
        }
        for(int x=phase;x<N-1;x+=2){
            Word a=top[x], b=top[x+1], c=bot[x], d=bot[x+1];
            Word p=a^b^c^d;
            a^=p; b^=p; c^=p; d^=p;
            a^=b&c; d^=a|b; b^=c&d; c^=d|a;
            top[x]=a; top[x+1]=b; bot[x]=c; bot[x+1]=d;
        }
    }
}

#else

static inline void step(Word *g, int phase){
    for(int y=phase;y<N;y+=2){
        Word *top=g+N*y, *bot=g+N*((y+1)%N);
        if(phase){
            Word a=top[N-1], b=top[0], c=bot[N-1], d=bot[0];
            Word p=a^b^c^d;
            a^=p; b^=p; c^=p; d^=p;
            a^=b&c; d^=a|b; b^=c&d; c^=d|a;
            top[N-1]=a; top[0]=b; bot[N-1]=c; bot[0]=d;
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

#endif
static void search(int index){
    byte g[CELLS]; memcpy(g,now,CELLS);
    int dt=index+MIN_AGE;
    for(int i=1;i<=dt;i++) scalar(g,i&1,back);
    Word *w=malloc(CELLS*sizeof(Word)); assert(w);
    int survivors[SITES], n=0;
    int phase=dt&1;
    for(int j=0;j<SITES;j++){
        int p=sites[j], x=p%N,y=p/N;
        int k=((x^phase)&1)+2*((y^phase)&1);
        int u=(x-(k&1)+N)%N, v=(y-(k>>1)+N)%N;
        int a=u+v*N, b=(u+1)%N+v*N, c=(a+N)%CELLS,d=(b+N)%CELLS;
        int m=g[a]+g[b]*2+g[c]*4+g[d]*8;
        int q=forwards[m][k];
        int next=q==1?a:q==2?b:q==4?c:q==8?d:-1;
        if(index>0 && next>=0 && lookup[next]>=0){
            outcome[index*SITES+j]=0x80000000U|lookup[next];
        } else {survivors[n++]=j;}
    }
    skipped[index]=SITES-n;
    for(int base=0;base<n;base+=128){
        int lanes=n-base<128?n-base:128;
        for(int i=0;i<CELLS;i++) w[i]=(Word)(-(Wide)g[i]);
        for(int r=0;r<lanes;r++) w[sites[survivors[base+r]]]^=(Word)((Wide)1<<r);
        for(int i=dt;i>=1;i--) step(w,i&1);
        for(int r=0;r<lanes;r++){
            int v=0;
            for(int i=0;i<25;i++) v=2*v+(int)(((Wide)w[tap[i]]>>r)&1);
            outcome[index*SITES+survivors[base+r]]=v;
        }
    }
    free(w);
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
        if(x<N/4||x>=3*N/4||y<N/4||y>=3*N/4) sites[idx++]=i;
    }
    assert(idx==SITES);
    int n=0;
    for(int w=3;w<=5;w++)for(int y=-2;y<=2;y++)for(int x=(w==3?-1:w==4?-2:2); x<=(w==3?1:w==4?-2:2);x++)tap[n++]=(N/2+y)*N+N/2+x;
    assert(n==25);

    memset(lookup,-1,sizeof lookup);
    for(int j=0;j<SITES;j++)lookup[sites[j]]=j;
    for(int k=0;k<4;k++)for(int v=0;v<16;v++)forwards[v][k]=fwd[v]^fwd[v^(1<<k)];
    double start=seconds();
    dispatch_apply(TIMES,DISPATCH_APPLY_AUTO,^(size_t index){ search((int)index); });
    int total=0;
    for(int i=1;i<TIMES;i++){
        total+=skipped[i];
        for(int j=0;j<SITES;j++){
            unsigned hit=outcome[i*SITES+j];
            if(hit>>31) outcome[i*SITES+j]=outcome[(i-1)*SITES+(hit&0x7fffffff)];
        }
    }
    double elapsed=1000*(seconds()-start);
    if(argc>2){
        FILE *file=fopen(argv[2],"wb"); assert(file);
        assert(fwrite(outcome,4,TIMES*SITES,file)==TIMES*SITES);fclose(file);
    }
    uint32_t checksum=0; for(int i=0;i<TIMES*SITES;i++)checksum+=outcome[i];
    printf("%d %d %d %d %u %.3f %u",N,MIN_AGE,TIMES,TIMES*SITES,seed,elapsed,checksum);
    int bits[4]={15,16,20,25};
    for(int b=0;b<4;b++){
        unsigned char *seen=calloc(1,1U<<bits[b]); assert(seen);
        unsigned count=0,first=0;
        for(int i=0;i<TIMES*SITES;i++){
            uint32_t z=outcome[i];
            unsigned j=b==0?z>>10:b==1?(((z>>13)<<4)|((z>>6)&15)):b==2?z>>5:z;
            if(!seen[j]){seen[j]=1;count++;}
            if(i==SITES-1)first=count;
        }
        printf(" %u/%u",first,count);free(seen);
    }
    printf(" %d",total);puts("");
    for(int pick=0;pick<12;pick++){
        unsigned id=pick==11?TIMES*SITES-1:pick*(TIMES*SITES/12)+pick;
        int age=MIN_AGE+id/SITES;
        byte g[CELLS];memcpy(g,now,CELLS);
        for(int i=1;i<=age;i++) scalar(g,i&1,back);
        g[sites[id%SITES]]^=1;
        for(int i=age;i;i--) scalar(g,i&1,fwd);
        uint32_t key=0;for(int j=0;j<25;j++)key=(key<<1)+g[tap[j]];
        assert(key==outcome[id]);
    }
}
