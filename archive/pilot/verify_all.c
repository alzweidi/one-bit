// check a witness for each 4x4 shape reported by the short rule on the 64x64 grid.
// test the state transitions with the 16-entry truth table instead of packed vectors.
#define main run_packed
#include "triple.c"
#undef main
static int witness[65536];
int main(int argc, char **argv){
    if (argc<2 || N!=64 || TIMES!=352 || MIN_AGE!=33) return 2;
    run_packed(argc,argv);
    for(int i=0;i<65536;++i)witness[i]=-1;
    for(int i=0;i<TIMES*SITES;i++){
        uint32_t z=outcome[i];
        int shape=((z>>13)<<4)|((z>>6)&15);
        if(witness[shape]<0)witness[shape]=i;
    }
    dispatch_apply(65536,DISPATCH_APPLY_AUTO,^(size_t shape){
        int id=witness[shape];
        assert(id>=0);
        int age=MIN_AGE+id/SITES;
        byte g[CELLS];memcpy(g,now,CELLS);
        for(int i=1;i<=age;i++) scalar(g,i&1,back);
        int p=sites[id%SITES];
        assert(p%64<16||p%64>=48||p/64<16||p/64>=48);
        g[p]^=1;
        for(int i=age;i>0;i--) scalar(g,i&1,fwd);
        unsigned res=0;
        for(int y=30;y<34;++y)for(int x=31;x<34;++x)res=2*res+g[64*y+x];
        for(int y=30;y<34;++y)res=2*res+g[64*y+30];
        assert(res==shape);
    });
    puts("All 65536 scalar replays matched");
}
