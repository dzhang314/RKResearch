#include <array>
#include <vector>
#include <cmath>
#include <fstream>
#include <iostream>
#include <iomanip>
#include <sstream>
#include <string>
#include <cstdlib>
#include <limits>
#include <cassert>
#include <cfenv>
#include <quadmath.h>
using namespace std;
using LD=long double;
using QD=__float128;
template<class T> using V=array<T,3>;
template<class T> T parse(const string &s);
template<> LD parse<LD>(const string&s){return strtold(s.c_str(),nullptr);}
template<> QD parse<QD>(const string&s){return strtoflt128(s.c_str(),nullptr);}
template<class T> string out(T x);
template<> string out(LD x){ostringstream q;q<<setprecision(23)<<scientific<<x;return q.str();}
template<> string out(QD x){char buf[128];quadmath_snprintf(buf,sizeof(buf),"%.40Qe",x);return buf;}
template<class T> T sn(T a);template<> LD sn(LD a){return sinl(a);}template<> QD sn(QD a){return sinq(a);}
template<class T> T cs(T a);template<> LD cs(LD a){return cosl(a);}template<> QD cs(QD a){return cosq(a);}
template<class T> T at(T a,T b);template<> LD at(LD a,LD b){return atan2l(a,b);}template<> QD at(QD a,QD b){return atan2q(a,b);}
template<class T> T ab(T x){return x<0?-x:x;}
template<class T> bool ok(T x){return x==x&&ab(x)<T(1e8);}
template<class T> struct Tab{int id,p,s;vector<vector<pair<int,T>>>a;vector<pair<int,T>>b;};
template<class T> vector<Tab<T>> readtab(string path){
 ifstream f(path);int n;f>>n;vector<Tab<T>>v;
 for(int k=0;k<n;k++){Tab<T>t;f>>t.id>>t.p>>t.s;t.a.resize(t.s);
  auto read=[&](vector<pair<int,T>>&r){int m;f>>m;for(int j=0;j<m;j++){int i;string s;f>>i>>s;r.emplace_back(i,parse<T>(s));}};
  for(auto &u:t.a)read(u);read(t.b);v.push_back(t);
 }assert(f.good()||f.eof());return v;
}
template<class T> V<T> rhs(int m,const V<T>&x){
 T a=x[0],b=x[1],c=x[2];
 if(m==0){T I=a*a+b*b,w=1+I/2;return {-w*b,w*a,0};}
 if(m==1)return {b,-sn(a),0};
 if(m==2){T I=a*a+b*b,r=1-I,w=2-I;return {r*a-w*b,r*b+w*a,0};}
 if(m==3)return {10*(b-a),28*a-b-a*c,a*b-(T(8)/3)*c};
 return {-b-c,a+b/5,T(1)/5+c*(a-T(57)/10)};
}
template<class T> struct Err{V<T>B{},quad{};};
template<class T> V<T> step(int m,const Tab<T>&t,const V<T>&y,T h,Err<T>*err=nullptr){
 V<T>K[32],S[32];int d=m<3?2:3;
 for(int i=0;i<t.s;i++){V<T>v{};for(auto [j,a]:t.a[i])for(int k=0;k<d;k++)v[k]+=a*K[j][k];
  V<T>u=y;for(int k=0;k<d;k++)u[k]+=h*v[k];S[i]=v;K[i]=rhs(m,u);
 }
 V<T>L{},P{},Q{};
 for(auto [i,b]:t.b)for(int k=0;k<d;k++){L[k]+=b*K[i][k];if(err){P[k]+=b*S[i][k]*K[i][k];Q[k]+=b*(y[k]+h*S[i][k])*K[i][k];}}
 V<T>z=y;
 for(int k=0;k<d;k++){z[k]+=h*L[k];if(err){err->B[k]=h*h*(L[k]*L[k]-2*P[k]);err->quad[k]=2*h*Q[k];}}
 return z;
}
template<class T> T invariant(int m,const V<T>&y){return m==1?y[1]*y[1]/2+1-cs(y[0]):y[0]*y[0]+y[1]*y[1];}
template<class T> T phase(int m,const V<T>&y){return m==1?at(sn(y[0]/2),y[1]/2):at(y[1],y[0]);}
template<class T> void periodic(string table,int m,string hs,int M,int only){
 auto v=readtab<T>(table);T h=parse<T>(hs),pi=at(T(0),T(-1));
 for(auto&t:v){if(only>=0&&t.id!=only)continue;
  V<T>y=m==1?V<T>{0,1,0}:V<T>{1,0,0};T old=phase(m,y),I0=m==1?T(1)/2:T(1),peak=0;
  long wrap=0;bool bad=false;
  for(int i=1;i<=256*M;i++){y=step(m,t,y,h);if(!ok(y[0])||!ok(y[1])){cout<<"F\t"<<m<<'\t'<<t.id<<'\t'<<M<<'\t'<<i<<'\n';bad=true;break;}
    T ph=phase(m,y),dp=ph-old;if(dp>pi)--wrap;if(dp<-pi)++wrap;old=ph;
    T ie=ab(invariant(m,y)-I0);if(ie>peak)peak=ie;
    if(i%M==0){int n=i/M;if(n==1||n==8||n==32||n==128||n==256)
      cout<<"P\t"<<m<<'\t'<<t.id<<'\t'<<M<<'\t'<<n<<'\t'<<out(y[0])<<'\t'<<out(y[1])<<'\t'<<wrap<<'\t'<<out(ph)<<'\t'<<out(peak)<<'\n';}
  }cout.flush();
 }
}
LD kernelTaylor(int m,int p,const V<LD>*a,int j){
 LD x=a[p][0],y=a[p][1],z=a[p][2],xy=0,xz=0;
 for(int k=0;k<=p;k++){xy+=a[k][0]*a[p-k][1];xz+=a[k][0]*a[p-k][2];}
 if(m==3){if(j==0)return 10*(y-x);if(j==1)return 28*x-y-xz;return xy-(8.L/3)*z;}
 if(j==0)return -y-z;if(j==1)return x+y/5;return (p==0?1.L/5:0.L)+xz-(57.L/10)*z;
}
V<LD> taylor(int m,V<LD>y,LD h){
 V<LD>a[17]{};a[0]=y;
 for(int p=0;p<16;p++){
   LD x=a[p][0],v=a[p][1],z=a[p][2],xy=0,xz=0;
   for(int k=0;k<=p;k++){xy+=a[k][0]*a[p-k][1];xz+=a[k][0]*a[p-k][2];}
   V<LD> f=m==3?V<LD>{10*(v-x),28*x-v-xz,xy-(8.L/3)*z}:V<LD>{-v-z,x+v/5,(p==0?1.L/5:0.L)+xz-(57.L/10)*z};
   for(int j=0;j<3;j++)a[p+1][j]=(h/(p+1))*f[j];
 }
 V<LD> r=a[16];for(int n=15;n>=0;n--)for(int j=0;j<3;j++)r[j]+=a[n][j];return r;
}
struct Kahan{LD sum=0,c=0;void add(LD x){LD y=x-c,t=sum+y;c=(t-sum)-y;sum=t;}};
void chaotic(string table,int m,string hs,int burn,int sample,int block,string ob,string seedfile,int ref,int only){
 auto v=readtab<LD>(table);LD h=parse<LD>(hs),o=parse<LD>(ob);
 int nb=llroundl(burn/h),N=llroundl(sample/h),B=llroundl(block/h),O=llroundl(o/h),R=llroundl(2/h);
 assert(nb*h==burn&&N*h==sample&&B*h==block&&O*h==o);
 ifstream a(seedfile);int nseed;a>>nseed;vector<V<LD>>s(nseed);
 for(auto& x:s)for(auto& z:x){string k;a>>k;z=parse<LD>(k);}
 auto run=[&](int id,const Tab<LD>*t){
  for(int j=0;j<nseed;j++){
    V<LD>y=s[j];bool bad=false;int c=0;Kahan val[7],BA[3],QU[3];V<LD>start{};
    for(int i=1;i<=nb+N;i++){
      if(i==nb+1||((i-nb-1)%B==0&&i>nb)){start=y;for(auto&q:val)q={};for(auto&q:BA)q={};for(auto&q:QU)q={};c=0;}
      Err<LD> e;
      y=ref?taylor(m,y,h):step(m,*t,y,h,i>nb?&e:nullptr);
      if(!ok(y[0])||!ok(y[1])||!ok(y[2])){cout<<"F\t"<<m<<'\t'<<id<<'\t'<<j<<'\t'<<i<<'\n';bad=true;break;}
      if(i<=nb)continue;
      int k=i-nb;
      if(!ref)for(int l=0;l<3;l++){BA[l].add(e.B[l]);QU[l].add(e.quad[l]);}
      if(k%O==0){LD x=y[0],v=y[1],z=y[2];LD al[7]={x,v,z,x*x,v*v,z*z,x*v};for(int l=0;l<7;l++)val[l].add(al[l]);c++;}
      if(ref&&k%R==0)cout<<"S\t"<<m<<'\t'<<id<<'\t'<<j<<'\t'<<k/R<<'\t'<<out(y[0])<<'\t'<<out(y[1])<<'\t'<<out(y[2])<<'\n';
      if(k%B==0){
        cout<<"C\t"<<m<<'\t'<<id<<'\t'<<j<<'\t'<<k/B;
        for(auto&q:val)cout<<'\t'<<out(q.sum/c);
        for(int l=0;l<3;l++)cout<<'\t'<<out(BA[l].sum/block);
        for(int l=0;l<3;l++)cout<<'\t'<<out((y[l]*y[l]-start[l]*start[l]-QU[l].sum)/block);
        cout<<'\n';cout.flush();
      }
    }
  }
 };
 if(ref)run(-ref,nullptr);else for(auto&t:v)if((only<0||t.id==only)&&t.id<20)run(t.id,&t);
}
int main(int argc,char**argv){
 fesetround(FE_TONEAREST);assert(numeric_limits<LD>::digits==64);
 string cmd=argv[1];
 if(cmd=="periodic"){int bits=atoi(argv[2]),m=atoi(argv[4]),M=atoi(argv[6]),only=atoi(argv[7]);
   if(bits==64)periodic<LD>(argv[3],m,argv[5],M,only);else periodic<QD>(argv[3],m,argv[5],M,only);
 }else if(cmd=="chaotic"){chaotic(argv[2],atoi(argv[3]),argv[4],atoi(argv[5]),atoi(argv[6]),atoi(argv[7]),argv[8],argv[9],atoi(argv[10]),atoi(argv[11]));}
 else return 2;
 return 0;
}
