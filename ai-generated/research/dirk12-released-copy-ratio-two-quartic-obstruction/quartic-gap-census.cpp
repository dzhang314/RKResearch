#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
const int p=57649, order=(p-1)/4;
array<int,p> inv{};
array<bool,p> G{};
int mu[13][6]{}, ell[7]{};
inline int mod(long long a){a%=p;return int(a<0?a+p:a);}
inline int mul(int a,int b){return int((long long)a*b%p);}
inline int sub(int a,int b){return a>=b?a-b:a-b+p;}
inline int pw(int a,int n){int r=1;for(;n;n>>=1,a=mul(a,a))if(n&1)r=mul(r,a);return r;}
struct Poly {int c[11]{},d=0;};
inline void shrink(Poly &P){while(P.d>=0&&!P.c[P.d])--P.d;}
inline Poly extend(Poly A,int r) {
  Poly B;B.d=A.d+1;
  B.c[0]=mod(-(long long)A.c[0]*r);
  for(int i=1;i<=A.d;i++)B.c[i]=sub(A.c[i-1],mul(A.c[i],r));
  B.c[B.d]=A.c[A.d]; return B;
}
inline int ev(Poly A,int x){int r=0;for(int i=A.d;i>=0;i--)r=mod((long long)r*x+A.c[i]);return r;}
inline Poly gcdpoly(Poly A,Poly B){
  shrink(A);shrink(B);
  while(B.d>=0){
    if(B.d==0)return B;
    int q=inv[B.c[B.d]];
    while(A.d>=B.d){
      int j=A.d-B.d;
      int r=mul(A.c[A.d],q);
      for(int i=0;i<=B.d;i++)A.c[i+j]=sub(A.c[i+j],mul(r,B.c[i]));
      shrink(A);
    }
    swap(A,B);
  }
  return A;
}
inline int moment(Poly A,int k,int j) {
  long long q=0;for(int i=0;i<=A.d;i++)q+=(long long)A.c[i]*mu[i+k][j];return mod(q);
}
bool mixed(int z,int u,int c,int d) {
  Poly P;P.c[0]=1;for(int x:{z,u,c,d})P=extend(P,x);
  int r[4];for(int j=0;j<4;j++)r[j]=moment(P,j+1,3);
  int H=sub(mul(r[0],r[2]),mul(r[1],r[1]));
  int N=sub(mul(r[0],r[3]),mul(r[1],r[2]));
  int T=sub(mul(r[1],r[3]),mul(r[2],r[2]));
  int m[3],v[3];for(int j=0;j<3;j++){m[j]=moment(P,j+1,1);v[j]=moment(P,j+1,2);}
  int J1=mod((long long)H*m[2]-(long long)N*m[1]+(long long)T*m[0]);
  int J2=mod((long long)H*v[2]-(long long)N*v[1]+(long long)T*v[0]);
  int Lm=sub(mul(r[1],m[0]),mul(r[0],m[1]));int Lv=sub(mul(r[1],v[0]),mul(r[0],v[1]));
  int theta=mod((long long)m[2]*Lv-(long long)v[2]*Lm
    +(long long)r[2]*sub(mul(m[0],v[1]),mul(m[1],v[0])));
  int q[2]={};
  for(int k=1;k<=2;k++)
    for(int i=0;i<=4;i++)q[k-1]=mod(q[k-1]+(long long)P.c[i]*mul(pw(z,i+k),ell[i+k]));
  auto read=[&](int j){return sub(mul(q[1],moment(P,1,j)),mul(q[0],moment(P,2,j)));};
  int E=mod(10ll*J1*read(3)-30ll*J2*read(2)+6ll*theta*read(5));
  return E==0;
}
long long cliques=0,roots=0,paid=0,mixedcount=0;
array<long long,7> degrees{};
void clear(int z, array<int,4> a) {
  roots++;
  if(!G[z])return;
  paid++;
  int u=z*2%p;
  array<int,4> X{};for(int i=0;i<4;i++)X[i]=mul(z,a[i]);
  cout<<"body "<<z<<" "<<u;for(int x:X)cout<<" "<<x;

  cout<<" / normalized";for(int x:a)cout<<" "<<x;
  int n=0;
  for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(mixed(z,u,X[i],X[j])){n++;cout<<" mixed "<<X[i]<<","<<X[j];}
  cout<<"\n";
  mixedcount+=n;
}
void test(Poly P,array<int,4> a){
  cliques++;
  Poly S,U;S.d=U.d=6;
  for(int i=0;i<=6;i++){
    S.c[6-i]=mul(P.c[i],mu[i+1][3]);
    U.c[6-i]=mul(P.c[i],mu[i+2][3]);
  }
  auto Q=gcdpoly(S,U);assert(Q.d>=0);assert(Q.d<=6);degrees[Q.d]++;
  if(Q.d==0)return;
  if(Q.d==1){clear(mul(mod(-Q.c[0]),inv[Q.c[1]]),a);return;}
  for(int z=1;z<p;z++)if(!ev(Q,z))clear(z,a);
}
int main(){
  for(int i=2;i*i<=p;i++)assert(p%i!=0);
  inv[1]=1;for(int i=2;i<p;i++)inv[i]=mod(p-(long long)(p/i)*inv[p%i]);
  for(int k=0;k<=12;k++){
    mu[k][0]=inv[k+1];
    for(int j=1;j<=5&&j+k<=12;j++)mu[k][j]=mul(mul(j,inv[k+j+1]),mu[k][j-1]);
  }
  for(int i=1;i<p;i++)G[i]=pw(i,order)==1;
  for(int i:{-1,2,3,5,7,11,131})assert(G[mod(i)]);
  for(int j=0;j<7;j++)ell[j]=mod(621ll*pw(p-1,j)-2125ll*pw(mul(3,inv[5]),j)+108000ll*pw(mod(-inv[5]),j));
  vector<int> A;for(int j=3;j<p;j++){if(G[j]&&G[j-1]&&G[j-2])A.push_back(j);}
  const int n=A.size(), w=(n+63)/64;
  vector<vector<uint64_t>> adj(n,vector<uint64_t>(w));
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(G[A[j]-A[i]])adj[i][j/64]|=uint64_t(1)<<(j%64);
  Poly Q;Q.c[0]=1;Q=extend(extend(Q,1),2);
  cout<<"p "<<p<<" subgroup size "<<count(G.begin(),G.end(),true)<<" common neighbours "<<n<<endl;
  vector<Poly> B(n);for(int i=0;i<n;i++)B[i]=extend(Q,A[i]);
  for(int i=0;i<n;i++){
    for(int j=i+1;j<n;j++)if((adj[i][j/64]>>(j%64))&1){
      Poly C=extend(B[i],A[j]);
      for(int a=j/64;a<w;a++){
        uint64_t K=adj[i][a]&adj[j][a];
        while(K){
          int k=a*64+__builtin_ctzll(K);K&=K-1;
          Poly D=extend(C,A[k]);
          for(int b=k/64;b<w;b++){
            uint64_t L=adj[i][b]&adj[j][b]&adj[k][b];
            while(L){
              int l=b*64+__builtin_ctzll(L);L&=L-1;
              test(extend(D,A[l]),{A[i],A[j],A[k],A[l]});
            }
          }
        }
      }
    }
  }
  cout<<"quartic gap cliques "<<cliques<<" gcd by degree";for(auto a:degrees)cout<<" "<<a;
  cout<<"\nall scale field roots "<<roots<<"; roots in required group "<<paid
      <<"; compatible late-pair mixed roots "<<mixedcount<<endl;
}
