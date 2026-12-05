#define main solver_main
#include "solver.cpp"
#undef main
int main(int argc,char **argv){
 int m=atoi(argv[1]);LD h=parse<LD>(argv[2]);V<LD>y={parse<LD>(argv[3]),parse<LD>(argv[4]),parse<LD>(argv[5])};
 auto z=taylor(m,y,h);for(int k=0;k<3;k++)cout<<out(z[k])<<'\n';
}
