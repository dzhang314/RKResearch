#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using V=vector<int>;
constexpr int p=13,N=10;
int I[p]={0,1,7,9,10,8,11,2,5,3,4,6,12};
int m(int x){int r=x%p;return r<0?r+p:r;}
int pw(int x,int k){int z=1;for(;k;k--)z=m(z*x);return z;}
using Bits=bitset<p*p>;
using A=array<int,N>;
struct Mesh{int id,old,ms,n0,s0,c;A X{},Y{},W{},G{},L{};};
struct State{int id,b,old;A X{},Y{},W{},U{},V{},D{};};
struct Ct{uint64_t shape=0,first=0,highzero=0,complete=0;array<uint64_t,11> pass{},fail{};} ct;
Bits allowed[p][p][p];
Bits fit(const State&s,const V&R,int j,Bits q){
 int n=R.size(),y=s.Y[j],w=s.W[j],u=s.U[j],v=s.V[j],b=s.b;
 array<array<int,N+3>,6>A0{};
 for(int i=0;i<n;i++){
  int c=R[i],z=s.Y[c],q1=s.W[c];
  A0[0][i]=q1;A0[1][i]=m(q1*z);A0[2][i]=m(q1*z*z);A0[3][i]=m(q1*z*z*z);
  A0[4][i]=s.U[c];A0[5][i]=s.V[c];
 }
 int beta=m(-2+4*b*I[3]);
 A0[0][n]=m(y*w);
 A0[1][n]=m(y*y*w*I[2]+u);
 A0[2][n]=m(pw(y,3)*w*I[3]+2*I[3]*u+beta*v);
 A0[3][n]=m(pw(y,4)*w*I[4]+I[2]*u+(b*b-2)*v);
 A0[4][n]=v;
 A0[3][n+1]=m((y-b)*v);A0[5][n+2]=m((y-b)*v);
 int rank=0;
 for(int c=0;c<n&&rank<6;c++){
  int j=rank;while(j<6&&!A0[j][c])j++;
  if(j==6)continue;
  swap(A0[j],A0[rank]);int inv=I[A0[rank][c]];
  for(int k=c;k<n+3;k++)A0[rank][k]=m(A0[rank][k]*inv);
  for(int i=rank+1;i<6;i++)if(A0[i][c]){
   int f=A0[i][c];
   for(int k=c;k<n+3;k++)A0[i][k]=m(A0[i][k]-f*A0[rank][k]);
  }
  rank++;
 }
 for(int i=rank;i<6;i++)q &= allowed[A0[i][n]][A0[i][n+1]][A0[i][n+2]];
 return q;
}
void dfs(const State&s,V&R,int mask,Bits av){
 int n=R.size();ct.pass[n]++;
 if(n==N){
  ct.complete++;
  if(ct.complete<=32){
   cout<<"possible hidden-u low continuation mesh "<<s.id<<" a1 score "<<s.W[9]<<" slope choices "<<av.count()<<'\n';
   for(const auto&v:{s.X,s.W,s.U,s.V,s.D}){for(int i:R)cout<<v[i]<<' ';cout<<'\n';}
  }
  return;
 }
 for(int j=1;j<N;j++)if(!(mask>>j&1)){
  Bits z=fit(s,R,j,av);
  if(z.none()){ct.fail[n]++;continue;}
  R.push_back(j);dfs(s,R,mask|(1<<j),z);R.pop_back();
 }
}
int main(int argc,char**argv){
 assert(argc==2);
 for(int a=0;a<p;a++)for(int b=0;b<p;b++)for(int c=0;c<p;c++)
  for(int d=0;d<p;d++)for(int e=0;e<p;e++)if(!m(a+b*d+c*e))allowed[a][b][c].set(d*p+e);
 ifstream f(argv[1]);int n,nt;assert(f>>n>>nt);
 for(int i=0;i<n;i++){
  Mesh M;f>>M.id>>M.old>>M.ms>>M.n0>>M.s0>>M.c;
  for(int j=0;j<8;j++){f>>M.X[j];M.Y[j]=m(1-M.X[j]);}
  for(int j=0;j<8;j++)f>>M.W[j];
  for(int j=0;j<8;j++)f>>M.G[j];
  for(int j=0;j<8;j++)f>>M.L[j];
  M.X[9]=0;M.Y[9]=1;
  for(int h=1;h<8;h++)for(int j=0;j<p;j++){
   // Twelve directions (1,d2), d2 != 1, plus (0,1).
   int d1=j==1?0:1,d2=j;
   if(M.W[h]&&d1&&d2)continue;
   A X=M.X,Y=M.Y,W=M.W,Q=M.G,D{};
   X[8]=X[h];Y[8]=Y[h];
   D[h]=d1;D[8]=d2;
   W[h]=d1?0:M.W[h];W[8]=d2?0:M.W[h];
   Q[h]=m(M.G[h]*d2*I[m(d2-d1)]);
   Q[8]=m(-M.G[h]*d1*I[m(d2-d1)]);
   assert(m(Q[h]+Q[8])==M.G[h] && !m(d1*Q[h]+d2*Q[8]));
   int empty=-1;
   for(int j=1;j<9;j++)if(!Q[j]){assert(empty<0);empty=j;}
   ct.shape++;
   for(int b0=1;b0<9;b0++)if(Q[b0]&&W[b0]){
    int b=Y[b0];
    int z=m(-b*b*W[b0]*I[4]*I[Q[b0]]);
    ct.first++;
    for(int W0=1;W0<p;W0++){
     State s{M.id,b,m(M.old-W0),X,Y,W,{},{},D};
     s.W[9]=W0;s.U[9]=m(-W0*I[2]);
     for(int j=0;j<9;j++)s.V[j]=m(z*Q[j]);
     assert(s.V[b0]&&!s.U[b0]);
     ct.highzero++;
     for(int loc=-1;loc<2;loc++){
      V R={0,9,b0};
      if(loc>=0){
       if(empty<0||s.W[empty])continue;
       R.insert(R.begin()+loc+1,empty);
      }
      int mask=1;V prefix{0};Bits z;z.set();
      for(size_t t=1;t<R.size();t++){
       int j=R[t];z=fit(s,prefix,j,z);mask|=1<<j;prefix.push_back(j);
      }
      assert(z.any());
      dfs(s,R,mask,z);
     }
    }
   }
  }
 }
 cout<<"hidden-u dirty pair meshes "<<n<<" physical profile directions "<<ct.shape
     <<" possible first visible anchors "<<ct.first<<" scored high-zero choices "<<ct.highzero
     <<" complete physical "<<ct.complete<<'\n';
 cout<<"literal lengths:";for(auto a:ct.pass)cout<<' '<<a;cout<<'\n';
 cout<<"failed outgoing:";for(auto a:ct.fail)cout<<' '<<a;cout<<'\n';
 return ct.complete?1:0;
}
