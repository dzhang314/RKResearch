// Modular projective survival of the compact head/tail cubic and both splits.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <tuple>
#include <vector>
using V=std::vector<int>;
using Row=std::array<int,3>;
int p;
V inv;
int dot(int n){n%=p;return n<0?n+p:n;}
int scale(int a,int b){return dot(a*b);}
int md(int a,int b){assert(b);return dot(a*inv[b]);}
int vp(const V& A,int x){int z=0;for(auto k=A.rbegin();k!=A.rend();k++)z=dot(z*x+*k);return z;}
int vi(const V& A,int k){int z=0;for(int j=0;j<(int)A.size();j++){assert(j+k+1<p);z=dot(z+A[j]*inv[j+k+1]);}return z;}
V mul(const V& a,const V& b){V z(a.size()+b.size()-1);for(int i=0;i<(int)a.size();i++)for(int j=0;j<(int)b.size();j++)z[i+j]=dot(z[i+j]+a[i]*b[j]);return z;}
V add(const V& a,const V& b,int s=1){V z(std::max(a.size(),b.size()));for(int i=0;i<(int)a.size();i++)z[i]=a[i];for(int j=0;j<(int)b.size();j++)z[j]=dot(z[j]+s*b[j]);return z;}
V roots(std::initializer_list<int> a){V z{1};for(int u:a)z=mul(z,V{dot(-u),1});return z;}
V rem(V a,const V& b){ assert(b.back()==1);
    for(int i=(int)a.size()-1;i>=(int)b.size()-1;i--){
      int x=a[i];int d=i-b.size()+1;
      if(x)for(int j=0;j<(int)b.size();j++)a[d+j]=dot(a[d+j]-x*b[j]);
    }
    a.resize(b.size()-1);return a;
}
bool sq(int x){if(!x)return true;for(int i=1;i<=p/2;i++) if(i*i%p==x)return true;return false;}
int mdV(int c,int i){
 if(i==0)return dot(((75*c-108)*c+45)*c-5);
 if(i==1)return dot(-3*(((175*c-244)*c+97)*c-10));
 if(i==2)return dot(3*(((350*c-476)*c+183)*c-18));
 return dot(-15*(((42*c-56)*c+21)*c-2));
}
struct Gate{
  int c,g,r,h,f,k,l,o;
  V T,M,JM,B,H,Phi;
  std::array<Row,2> F0,F1;
  Gate(int c0,int g0,int r0):c(c0),g(g0),r(r0){}
  bool init(){
    if(!c || c==1)return false;
    M=mul({0,0,1},roots({c,c})); JM={0};for(int j=0;j<(int)M.size();j++)JM.push_back(md(M[j],j+1));
    V A=mul(roots({1,g,r}),JM);
    int u=vi(A,0);if(!u)return false;
    h=md(vi(A,1),u);V S=roots({1,g,h,r}); for(auto& x:S)x=dot(-x);
    A=mul(M,S); u=vi(A,0); if(!u)return false;
    f=md(vi(A,1),u); if(!f || f==c || !g || !h)return false;
    T=roots({f,g,h}); B=roots({0,1,c});
    k=vi(mul(mul(B,T),roots({c,r})),0);
    V CL{0,1,dot(-14),dot(56),dot(-84),dot(42)};
    int cl=vp(CL,c);if(!cl)return false;
    int a=md(vp(JM,c),cl);
    if(!a)return false;
    int f3=md(dot(vp(JM,f)-a*vp(CL,f)),dot(f*(f-c)));
    int af=md(dot(-u*f3),md(a,c));
    l=md(dot(af-k),f);
    o=dot(((210*c-336)*c+168)*c-28);
    V Vc{mdV(c,0),mdV(c,1),mdV(c,2),mdV(c,3)};
    H=add(Vc,T,dot(-md(Vc[0],T[0])));assert(!H[0]);
    Phi=mul(roots({1,c}),H);
    F0=rows({0,dot(-c),1},0);
    F1=rows({1,o},1);
    return true;
  }
  int direction(const V& Q)const{
    V D=mul(B,Q);
    V L{dot(T[1]*vi(D,0)+T[2]*vi(D,1)+vi(D,2)),
        dot(T[2]*vi(D,0)+vi(D,1)),vi(D,0)};
    V W{H[1],H[2],H[3]}; L=rem(mul(L,W),T);
    return dot(k*L[1]-l*L[0]);
  }
  std::array<Row,2> rows(const V& P,int tau)const{
    V P0=mul(mul(B,P),T);
    int E0=vi(P0,0),E1=vi(P0,1);
    int kk=dot(k*tau),ell=dot(l*tau);
    Row a{dot(E0*r*c*c-2*kk*c),
          dot(-E0*r*c-E0*c*c+E1*c+2*kk-ell*c),
          dot(-E1*r*c*c+kk*c*c)};
    P0=mul(Phi,P);
    Row b{dot(-vi(P0,1)),vi(P0,0),vi(P0,2)};
    return {a,b};
  }
  int result(int t,int u,std::array<int,4>* out=nullptr)const{
    Row a,b;for(int i=0;i<3;i++){
      a[i]=dot(F0[0][i]*u+F1[0][i]*t);b[i]=dot(F0[1][i]*u+F1[1][i]*t);
    }
    int D=dot(a[0]*b[1]-a[1]*b[0]);
    int Ns=dot(a[1]*b[2]-a[2]*b[1]);
    int Np=dot(a[2]*b[0]-a[0]*b[2]);
    V P{t,dot(-u*c+t*o),u};
    int C=direction(mul(P,V{Np,dot(-Ns),D}));
    if(out)*out={D,Ns,Np,C};
    if(C)return 0;
    int s=dot(c*u-o*t);
    return sq(dot(s*s-4*t*u)) && sq(dot(Ns*Ns-4*Np*D));
  }
};
void mod(int P){
 p=P;inv=V(p);for(int i=1;i<p;i++)for(int j=1;j<p;j++)
  if(i*j%p==1){inv[i]=j;break;}
}
struct Rat{
  int a,b;
  int mod(int P)const{return b%P?md(dot(a),b%P):-1;}
  friend std::ostream& operator<<(std::ostream& s,const Rat& r){return s<<r.a<<"/"<<r.b;}
};
struct Mod{
  int p;
  V inv0;
  std::vector<unsigned char> cache;
  V r;
  Mod(int P,const std::vector<Rat>& q):p(P),cache(P*P*P),r(q.size()){
    mod(p);inv0=inv;for(int i=0;i<(int)q.size();i++)r[i]=q[i].mod(p);
  }
  bool allow(int i,int j,int k){
    int a=r[i],b=r[j],c=r[k];if(std::min({a,b,c})<0)return true;
    auto& x=cache[(a*p+b)*p+c];
    if(x)return x==2;
    ::p=p;::inv=inv0;
    Gate G(a,b,c);
    if(!G.init() || !dot(G.k+G.l)){x=2;return true;}
    if(G.result(1,0)){x=2;return true;}
    for(int i=0;i<p;i++)if(G.result(i,1)){x=2;return true;}
    x=1;return false;
  }
};
int main(int argc,char**argv){
 if(argc>1 && std::string(argv[1])=="--check"){
   int P,c,g,R;std::cin>>P>>c>>g>>R;
   mod(P);Gate G(c,g,R);if(!G.init())return 0;
   std::cout<<G.h<<" "<<G.f<<" "<<G.k<<" "<<G.l<<"\n";
   std::array<int,4> a;
   for(int t=0;t<4;t++){
     G.result(t,1,&a);for(int z:a)std::cout<<z<<" ";std::cout<<"\n";
   }
   G.result(1,0,&a);for(int z:a)std::cout<<z<<" ";std::cout<<"\n";
   return 0;
 }
 int H=argc>1?atoi(argv[1]):8;
 std::vector<Rat> q;
 for(int b=1;b<=H;b++)for(int a=-H;a<=H;a++)
  if(a&&a!=b&&std::gcd(a,b)==1)q.push_back({a,b});
 std::sort(q.begin(),q.end(),[](const auto& a,const auto& b){
  return std::make_tuple(std::max(abs(a.a),a.b),abs(a.a)+a.b,a.b,a.a)<
   std::make_tuple(std::max(abs(b.a),b.b),abs(b.a)+b.b,b.b,b.a);
 });
 std::vector<Mod> ms;
 for(int p:{11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109})
   ms.emplace_back(p,q);
 std::vector<int> count(ms.size());
 size_t all=0,ok=0;
 for(int i=0;i<(int)q.size();i++)for(int j=0;j<(int)q.size();j++)if(j!=i)
  for(int k=0;k<(int)q.size();k++)if(k!=i&&k!=j){
    all++;
    size_t m=0;
    while(m<ms.size()&&ms[m].allow(i,j,k)){count[m]++;m++;}
    if(m==ms.size()){
      ok++;
      std::cout<<q[i]<<" "<<q[j]<<" "<<q[k]<<"\n";
    }
  }
 std::cerr<<"bounded outer anchors H="<<H<<" size "<<q.size()<<" tested "<<all<<" survive "<<ok<<"\n";
 for(size_t i=0;i<ms.size();i++)std::cerr<<(i?" ":"")<<ms[i].p<<":"<<count[i];
 std::cerr<<"\n";
}
