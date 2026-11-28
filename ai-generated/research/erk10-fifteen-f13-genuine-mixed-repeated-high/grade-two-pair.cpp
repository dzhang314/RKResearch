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
struct Mesh{int id,old;A X{},Y{},W{},G{};};
struct State{int id,a,b,old;A X{},Y{},W{},U{},V{},D{};};
struct Ct{uint64_t setup=0,shape=0,first=0,highzero=0,complete=0;
 array<uint64_t,11> pass{},fail{},rank{};} ct;
Bits allowed[p][p][p];
Bits fit(const State&s,const V&R,int j,Bits q){
 int n=R.size(),y=s.Y[j],w=s.W[j],u=s.U[j],v=s.V[j],a=s.a,b=s.b;
 array<array<int,N+3>,6>A0{};
 for(int i=0;i<n;i++){
  int c=R[i],z=s.Y[c],q1=s.W[c];
  A0[0][i]=q1;A0[1][i]=m(q1*z);A0[2][i]=m(q1*z*z);A0[3][i]=m(q1*z*z*z);
  A0[4][i]=s.U[c];A0[5][i]=s.V[c];
 }
 int beta=m(-2+4*b*I[m(3*a)]);
 A0[0][n]=m(y*w);
 A0[1][n]=m(y*y*w*I[2]+u);
 A0[2][n]=m(pw(y,3)*w*I[3]+2*a*I[3]*u+beta*v);
 A0[3][n]=m(pw(y,4)*w*I[4]+I[2]*a*a*u+(b*b*I[a]-2*a)*v);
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
   cout<<"possible hidden-u low continuation mesh "<<s.id<<" initial u ordinate "<<s.a<<" slope choices "<<av.count()<<'\n';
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

bool dual(const A&X,const A&W,const A&V,int h,A&d){
 array<A,N>M{};
 for(int j=0;j<N;j++){
  for(int k=0;k<6;k++)M[k][j]=m(W[j]*pw(X[j],k));
  for(int k=0;k<3;k++)M[7+k][j]=m(V[j]*pw(X[j],k));
 }
 M[6][h]=1;M[6][9]=12;
 vector<int>piv,free;
 for(int j=0;j<N;j++){
  int r=piv.size(),i=r;while(i<N&&!M[i][j])i++;
  if(i==N){free.push_back(j);continue;}
  swap(M[i],M[r]);int inv=I[M[r][j]];
  for(int k=j;k<N;k++)M[r][k]=m(M[r][k]*inv);
  for(int i=0;i<N;i++)if(i!=r&&M[i][j]){
   int t=M[i][j];for(int k=j;k<N;k++)M[i][k]=m(M[i][k]-t*M[r][k]);
  }
  piv.push_back(j);
 }
 ct.rank[piv.size()]++;
 vector<A>ys;
 for(int j:free){
  A r{};r[j]=1;
  for(size_t i=0;i<piv.size();i++)r[piv[i]]=m(-M[i][j]);
  ys.push_back(r);
 }
 assert(ys.size()<5);
 for(size_t j=0;j<ys.size();j++){
  int n=1;for(size_t k=j+1;k<ys.size();k++)n*=p;
  for(int t=0;t<n;t++){
   A r=ys[j];int z=t;
   for(size_t k=j+1;k<ys.size();k++){
    int a=z%p;z/=p;
    for(int i=0;i<N;i++)r[i]=m(r[i]+a*ys[k][i]);
   }
   int su=0,sv=0;
   for(int i=0;i<N;i++){int a=m(W[i]*r[i]*r[i]);su+=a;sv+=a*X[i];}
   if(!m(su)&&!m(sv)){assert(r[9]==r[h]);d=r;return true;}
  }
 }
 return false;
}
int main(int argc,char**argv){
 assert(argc==2);
 for(int a=0;a<p;a++)for(int b=0;b<p;b++)for(int c=0;c<p;c++)
  for(int d=0;d<p;d++)for(int e=0;e<p;e++)if(!m(a+b*d+c*e))allowed[a][b][c].set(d*p+e);
 ifstream f(argv[1]);int n,len;assert(f>>n>>len);assert(len==8);
 for(int i=0;i<n;i++){
  Mesh M;f>>M.id>>M.old;
  for(int j=0;j<8;j++){f>>M.X[j];M.Y[j]=m(1-M.X[j]);}
  for(int j=0;j<8;j++)f>>M.W[j];
  for(int j=0;j<8;j++)f>>M.G[j];
  M.X[8]=1;M.Y[8]=0;M.G[8]=M.G[0];
  for(int h=1;h<8;h++)for(int W1=1;W1<p;W1++)for(int Wh=1;Wh<p;Wh++)for(int sh=0;sh<14;sh++){
   int a=M.Y[h],a0=sh==13?0:1,c=sh==13?1:sh;
   A Q{},D{},U{},W=M.W,X=M.X,Y=M.Y;
   X[9]=X[h];Y[9]=Y[h];
   W[0]=W1;W[8]=m(M.W[0]-W1);
   W[h]=Wh;W[9]=m(M.W[h]-Wh);
   for(int j=1;j<9;j++)Q[j]=m(M.G[j]*(a0+c*M.X[j]));
   Q[9]=Q[h];Q[h]=0;
   U[h]=m(-a*a*W[h]*I[2]);U[9]=m(-U[h]);assert(U[h]);
   ct.setup++;
   if(!dual(X,W,Q,h,D))continue;
   ct.shape++;
   int empty=-1;
   for(int j=1;j<10;j++)if(j!=h&&!Q[j]){assert(empty<0);empty=j;}
   for(int b0=1;b0<10;b0++)if(b0!=h&&Q[b0]&&Y[b0]){
    int b=Y[b0];
    // At the first actual nonzero K u position, the prefix
    // has u=-aYw/2, even if both h copies have already entered.
    // Its own u is not generally zero if b=a.
    int st=m(b*b*W[b0]*I[2]+U[b0]);
    if(!st)continue;
    int xi=m(-a*I[2]*st*I[Q[b0]]);assert(xi);
    ct.first++;
    State s{M.id,a,b,M.old,X,Y,W,U,{},D};
    for(int j=0;j<N;j++)s.V[j]=m(xi*Q[j]);
    ct.highzero++;
    for(int loc=-1;loc<2;loc++){
     V R={0,h,b0};
     if(loc>=0){
      if(empty<0)continue;
      if(empty==9&&loc==0)continue;
      if(Y[empty]&&Y[empty]!=a&&W[empty])continue;
      R.insert(R.begin()+loc+1,empty);
     }
     int mask=1;V prefix{0};Bits z;z.set();
     for(size_t t=1;t<R.size()&&z.any();t++){
      int j=R[t];z=fit(s,prefix,j,z);mask|=1<<j;prefix.push_back(j);
     }
     if(z.none())continue;
     dfs(s,R,mask,z);
    }
   }
  }
 }
 cout<<"pure-D2 with endpoint pair and ordinary pair setup "<<ct.setup
     <<" literal dual survivors "<<ct.shape<<" true first v calibrations "<<ct.first
     <<" complete physical "<<ct.complete<<'\n';
 cout<<"literal dual matrix ranks:";for(auto a:ct.rank)cout<<' '<<a;cout<<'\n';
 cout<<"literal lengths:";for(auto a:ct.pass)cout<<' '<<a;cout<<'\n';
 cout<<"failed outgoing:";for(auto a:ct.fail)cout<<' '<<a;cout<<'\n';
 return ct.complete?1:0;
}
