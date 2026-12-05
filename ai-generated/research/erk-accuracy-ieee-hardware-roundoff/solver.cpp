// Explicitly controlled x86 scalar IEEE arithmetic. No implicit contraction.
#include <cstdint>
#include <bit>
#include <iostream>
#include <iomanip>
#include <fstream>
#include <vector>
#include <string>
#include <stdexcept>
#include <sstream>
#include <type_traits>
#include <limits>
#include <cfenv>
#include <cfloat>
#include <cmath>
#include <immintrin.h>
#include "rhs.hpp"

template<class T> using U=std::conditional_t<std::is_same_v<T,float>,uint32_t,uint64_t>;
template<class T> T rd(std::istream &i){uint64_t x=0;i>>std::hex>>x>>std::dec;if(!i)throw std::runtime_error("bad bits");return std::bit_cast<T>((U<T>)x);}
template<class T> uint64_t bits(T x){return std::bit_cast<U<T>>(x);}
template<class T> void print(T x){std::cout<<" "<<std::hex<<bits(x)<<std::dec;}

// The wrapper is not needed for performance. It makes the binary inspection
// unambiguous: explicit std::fma vs two separate machine instructions.
template<class T> __attribute__((noinline)) T separate(T a,T b,T x){return a*b+x;}
template<class T> __attribute__((noinline)) T fused(T a,T b,T x){return std::fma(a,b,x);}
template<class T> inline T ma(T a,T b,T x,bool f){return f?fused(a,b,x):separate(a,b,x);}

template<class T> struct Tableau {
  using Row=std::vector<std::pair<int,T>>;
  std::vector<Row> A;
  Row b;
  std::vector<T> c;
};
template<class T> std::vector<Tableau<T>> read_tables(const char* path){
    std::ifstream f(path);int M;f>>M;std::vector<Tableau<T>> tt(M);
    auto row=[&](std::istream& f, typename Tableau<T>::Row &R) {
        int n;f>>n; R.resize(n);
        for(auto& [j,v]:R){f>>j;v=rd<T>(f);}
    };
    for(int k=0;k<M;k++){
      int i,s;f>>i>>s;auto &t=tt.at(i);t.A.resize(s);t.c.resize(s);
      for(auto& R:t.A)row(f,R);
      row(f,t.b);
      for(T &v:t.c)v=rd<T>(f);
    }
    if(!f)throw std::runtime_error("table parse");return tt;
}
template<class T> struct Step{
    std::vector<T> delta,y;
};
template<class T> Step<T> rk(const Tableau<T>& tab,int model,T t,const std::vector<T>&y,T h,int policy){
    int d=y.size(),s=tab.A.size();
    std::vector<std::vector<T>> k(s,std::vector<T>(d));std::vector<T> Y(d),w(d);
    auto sums=[&](const typename Tableau<T>::Row &row){
       std::fill(w.begin(),w.end(),T(0));
       for(auto [j,a]:row)for(int l=0;l<d;l++)w[l]=ma(a,k[j][l],w[l],policy&1);
    };
    for(int i=0;i<s;i++){
       const auto &row=tab.A[i];
       if(row.empty())Y=y;
       else{sums(row);for(int l=0;l<d;l++)Y[l]=ma(h,w[l],y[l],policy&2);}
       T ti=timed(model)&&tab.c[i]!=T(0)?ma(h,tab.c[i],t,policy&2):t;
       rhs(model,ti,Y,k[i]);
    }
    sums(tab.b);Step<T> step;
    step.delta.resize(d);step.y.resize(d);
    for(int l=0;l<d;l++){
       step.delta[l]=h*w[l];
       step.y[l]=(policy&2)?fused(h,w[l],y[l]):y[l]+step.delta[l];
    }return step;
}
void setup(bool ftz){
    if(std::fesetround(FE_TONEAREST)!=0)throw std::runtime_error("rounding mode");
    unsigned m=_mm_getcsr();
    m&=~unsigned((1<<15)|(1<<6)); // gradual underflow, no DAZ.
    if(ftz)m|=(1<<15)|(1<<6);
    _mm_setcsr(m);
    std::feclearexcept(FE_ALL_EXCEPT);
}
template<class T> void environment(){
    if(!std::numeric_limits<T>::is_iec559||std::numeric_limits<T>::radix!=2||FLT_EVAL_METHOD!=0)
       throw std::runtime_error("not strict IEEE target format");
    std::cerr<<"digits="<<std::numeric_limits<T>::digits
       <<" sizeof="<<sizeof(T)<<" emin_at_normal="<<(std::numeric_limits<T>::min_exponent-1)
       <<" emax="<<(std::numeric_limits<T>::max_exponent-1)
       <<" FLT_EVAL_METHOD="<<FLT_EVAL_METHOD<<" fegetround="<<std::fegetround()
       <<" MXCSR=0x"<<std::hex<<_mm_getcsr()<<std::dec<<"\n";
}
template<class T> void run(const char* tables,const char* cases){
    environment<T>();
    auto tt=read_tables<T>(tables);std::ifstream f(cases);
    int idx,mi,model,n;uint64_t count=0,fail=0;int flagbits=0;
    while(f>>idx>>mi>>model>>n){
       T t=rd<T>(f),h=rd<T>(f);int d=dim(model);std::vector<T> start(d);for(T&u:start)u=rd<T>(f);
       for(int p=0;p<4;p++){
          std::feclearexcept(FE_ALL_EXCEPT);auto y=start;Step<T> v;
          for(int j=0;j<n;j++){
             // Shared external time grid: no accumulated clock drift.
             T tn=j==0?t:(timed(model)?fused(T(j),h,t):t);
             v=rk(tt.at(mi),model,tn,y,h,p);y=v.y;
          }
          int flags=std::fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW|FE_UNDERFLOW);
          flagbits|=flags;bool good=true;
          for(T x:v.delta)good&=std::isfinite(x);
          for(T x:v.y)good&=std::isfinite(x);
          fail+=!good;count++;
          std::cout<<idx<<" "<<p<<" "<<flags;for(T x:v.delta)print(x);for(T x:v.y)print(x);std::cout<<"\n";
       }
    }
    if(!f.eof())throw std::runtime_error("case parse");
    std::cerr<<"records="<<count<<" nonfinite="<<fail<<" flags="<<flagbits<<"\n";
}
template<class T> void probes(){
    environment<T>();
    int p=std::numeric_limits<T>::digits;
    T one=T(1),two=T(2),half=T(.5);
    T x=std::nextafter(one,two),a=T(3),b=T(-3);
    auto record=[&](const char*n,T s,T f){std::cout<<n;print(s);print(f);std::cout<<"\n";};
    T s0=separate(a,x,T(0)),f0=fused(a,x,T(0));
    T s1=separate(b,x,s0),f1=fused(b,x,f0);
    record("cancelling-weights-worse",separate(one,x,s1),fused(one,x,f1));
    s0=separate(T(-2),x,T(0));f0=fused(T(-2),x,T(0));
    record("reordered-weights-better",separate(a,x,s0),fused(a,x,f0));
    T denorm=std::numeric_limits<T>::denorm_min(),normal=std::numeric_limits<T>::min(),mx=std::numeric_limits<T>::max();
    record("subnormal-tie",separate(denorm,half,denorm),fused(denorm,half,denorm));
    record("half-min-normal",separate(normal,half,T(0)),fused(normal,half,T(0)));
    record("overflow-cancellation",separate(mx,two,-mx),fused(mx,two,-mx));
    // Euler y'=-y tiny state, h=1/2; plus deliberately subnormal input.
    T tiny=std::bit_cast<T>(U<T>(4));record("tiny-euler",separate(half,-tiny,tiny),fused(half,-tiny,tiny));
    // Euler on y'=1, N identical increments. No trajectory method error.
    // Kahan is a different implementation policy, not part of the four-way study.
    T h=std::ldexp(one,-p-1),ys=one,yf=one,yk=one,c=T(0);
    for(int i=0;i<1024;i++){
      ys=separate(h,one,ys);yf=fused(h,one,yf);
      T v=h-c,w=yk+v;c=(w-yk)-v;yk=w;
    }
    record("stagnation",ys,yf);
    record("compensated-stagnation",yk,c);
}
int main(int argc,char**argv){
    if(argc<4)return 2;std::string op=argv[1];int fmt=std::stoi(argv[2]);bool ftz=std::stoi(argv[3]);setup(ftz);
    if(op=="probe"){if(fmt==32)probes<float>();else probes<double>();}
    else if(op=="run"&&argc==6){if(fmt==32)run<float>(argv[4],argv[5]);else run<double>(argv[4],argv[5]);}
    else return 2;
}
