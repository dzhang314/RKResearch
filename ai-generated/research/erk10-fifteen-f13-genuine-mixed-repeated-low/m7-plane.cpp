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
Bits fitRows(const State&s,const V&R,int j,Bits q){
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
using Q6=array<int,6>;
Bits fitColumns(const State&s,const V&R,int j,Bits q){
 array<Q6,6> basis{};array<bool,6> occupied{};
 auto reduce=[&](Q6 &w){
  for(int k=0;k<6;k++)if(occupied[k]&&w[k]){
   int u=w[k];
   for(int i=k;i<6;i++)w[i]=m(w[i]-u*basis[k][i]);
  }
 };
 for(int i:R){
  int y=s.Y[i],w=s.W[i];
  Q6 v={w,m(w*y),m(w*pw(y,2)),m(w*pw(y,3)),s.U[i],s.V[i]};
  reduce(v);
  for(int k=0;k<6;k++)if(v[k]){
   assert(!occupied[k]);
   int t=I[v[k]];for(int l=k;l<6;l++)v[l]=m(v[l]*t);
   basis[k]=v;occupied[k]=true;break;
  }
 }
 int a=s.a,b=s.b,y=s.Y[j],w=s.W[j],u=s.U[j],v=s.V[j];
 int beta=m(4*b*I[m(3*a)]-2), j0=m(b*b*I[a]-2*a);
 Q6 C={m(w*y),m(w*pw(y,2)*I[2]+u),m(w*pw(y,3)*I[3]+2*a*I[3]*u+beta*v),
       m(w*pw(y,4)*I[4]+a*a*I[2]*u+j0*v),v,0};
 Q6 D={0,0,0,m((y-b)*v),0,0}, F={0,0,0,0,0,m((y-b)*v)};
 reduce(C);reduce(D);reduce(F);
 for(int i=0;i<6;i++)q &= allowed[C[i]][D[i]][F[i]];
 return q;
}
Bits fit(const State&s,const V&R,int j,Bits q){
#ifdef CROSS_AUDIT
 Bits a=fitRows(s,R,j,q), b=fitColumns(s,R,j,q);
 assert(a==b);
 return b;
#elif defined(COLUMN_AUDIT)
 return fitColumns(s,R,j,q);
#else
 return fitRows(s,R,j,q);
#endif
}
#ifdef SAMPLE_WITNESS
int witnessLen=0;
bool written=false;
void firstWitness(const State&s,const V&R,const Bits&q){
 if(written||R.size()!=static_cast<size_t>(witnessLen))return;
 written=true;
 int k=0;while(k<p*p&&!q.test(k))k++;
 assert(k<p*p);
 cerr<<"{\"mesh\":"<<s.id<<",\"a\":"<<s.a<<",\"b\":"<<s.b<<",\"slopes\":["<<k/p<<','<<k%p<<']';
 auto show=[&](const char*name,const A &Z){
  cerr<<",\""<<name<<"\":[";
  for(size_t i=0;i<R.size();i++){if(i)cerr<<',';cerr<<Z[R[i]];}
  cerr<<']';
 };
 show("x",s.X);show("y",s.Y);show("w",s.W);show("u",s.U);show("v",s.V);show("dirt",s.D);
 cerr<<"}\n";
}
#endif
void dfs(const State&s,V&R,int mask,Bits av){
 int n=R.size();ct.pass[n]++;
#ifdef SAMPLE_WITNESS
 firstWitness(s,R,av);
#endif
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

using P=array<int,p>;
int dot(const A&a,const A&b){int q=0;for(int i=0;i<N;i++)q+=a[i]*b[i];return m(q);}
A lin(const A&a,int d,const A&b,int e){A S{};for(int i=0;i<N;i++)S[i]=m(d*a[i]+e*b[i]);return S;}
struct Raw{int id,old;A x{},y{},wbase{},vb{},d1{},d2{};P W{},G{},L{};};
void rawsearch(const Raw&s,const A&u0,const A&D,const A&W){
 ct.shape++;
 int p1=dot(D,s.d1),p2=dot(D,s.d2);
 int e=dot(D,s.vb);
 int a0=-1;
 for(int i=1;i<N;i++)if(u0[i]){if(a0<0)a0=s.y[i];else assert(a0==s.y[i]);}
 assert(a0>=0);if(!a0)return;
 for(int u=1;u<N;u++)if(u0[u]&&W[u]){
  int a=s.y[u];assert(a&&a==a0);
  int z=m(-a*a*W[u]*I[2]*I[u0[u]]);
  A U=lin(u0,z,A{},0);
  int r1=s.d1[u],r2=s.d2[u];int end=m(p1*r2-p2*r1);
  assert(end);
  int j=m((-e*r2+p2*s.vb[u])*I[end]);
  int k=m((-p1*s.vb[u]+e*r1)*I[end]);
  A Vp=lin(s.vb,1,lin(s.d1,j,s.d2,k),1);
  assert(!Vp[0]&&!Vp[u]&&!dot(Vp,D));
  for(int q=1;q<=2;q++){
   int capture=0;
   for(int i=0;i<N;i++)capture+=D[i]*pw(s.x[i],q)*Vp[i];
   assert(!m(capture));
  }
  int empty=-1;
  for(int j=1;j<N;j++)if(j!=u&&!Vp[j]){assert(empty<0);empty=j;}
  int wold=s.old;for(int i=0;i<N;i++)if(!s.x[i])wold=m(wold-W[i]);
  for(int v=1;v<N;v++)if(Vp[v]&&s.y[v]){
   int b=s.y[v],T=m(b*b*W[v]*I[2]+U[v]);
   if(!T)continue;
   int scale=m(-a*I[2]*T*I[Vp[v]]);
   assert(scale);
   ct.first++;
   State s0{s.id,a,b,wold,s.x,s.y,W,U,lin(Vp,scale,A{},0),D};
   for(int loc=-1;loc<2;loc++){
    V R={0,u,v};
    if(loc>=0){
     if(empty<0)continue;
     if(loc==0&&(U[empty]||(s.y[empty]&&W[empty])))continue;
     if(loc==1&&m(2*U[empty]+a*s.y[empty]*W[empty]))continue;
     R.insert(R.begin()+loc+1,empty);
    }
    V Q{0};int mask=1;Bits z;z.set();
    for(size_t j=1;j<R.size()&&z.any();j++){
     int t=R[j];z=fit(s0,Q,t,z);Q.push_back(t);mask|=1<<t;
    }
    if(z.none())continue;
    dfs(s0,R,mask,z);
   }
  }
 }
}
void score(Raw &s,const A&D){
 int p1=dot(D,s.d1),p2=dot(D,s.d2);
 if(!p1&&!p2)return;
 A u0=lin(s.d1,p2,s.d2,-p1);
 bool can=false;for(int i=0;i<N;i++)if(u0[i]&&s.y[i])can=true;
 if(!can)return;
 int e=dot(s.wbase,D);
 ct.setup++;
 for(int j=0;j<p;j++){
  int d=0,t=0;
  if(p2){d=j;t=m((-e-p1*d)*I[p2]);}
  else{t=j;d=m(-e*I[p1]);}
  A w=lin(s.wbase,1,lin(s.d1,d,s.d2,t),1);assert(w[0]&&!dot(w,D));
  int s0=0,s1=0;for(int i=0;i<N;i++){int x=m(w[i]*D[i]*D[i]);s0+=x;s1+=x*s.x[i];}
  if(m(s0)||m(s1))continue;
  for(int q=1;q<=5;q++){
   int a=0;for(int i=0;i<N;i++)a+=w[i]*D[i]*pw(s.x[i],q);
   assert(!m(a));
  }
  rawsearch(s,u0,D,w);
 }
}
void chooseDirt(Raw&s,int h,int mode){
 V slots;for(int i=0;i<N;i++)if(s.x[i]==h)slots.push_back(i);
 // True projective normalization on the selected varying eigenspace.
 for(size_t j=0;j<slots.size();j++){
  int t=1;for(size_t k=j+1;k<slots.size();k++)t*=p;
  for(int c=0;c<t;c++){
   A d{};d[slots[j]]=1;int q=c;
   for(size_t k=j+1;k<slots.size();k++){d[slots[k]]=q%p;q/=p;}
   if(h){if(!mode)score(s,d);continue;}
   if(!mode){score(s,d);continue;}
   assert(s.wbase[0]==10);
   for(int alpha=1;alpha<p;alpha++){
    for(int i=1;i<N;i++)if(s.x[i])d[i]=m(alpha*s.L[s.x[i]]*I[s.x[i]]);
    assert(!d[0]);
    score(s,d);
   }
  }
 }
}
int main(int argc,char**argv){
 assert(argc==3);int mode=stoi(argv[2]);assert(mode==0||mode==1);
#ifdef SAMPLE_WITNESS
 witnessLen=mode?4:5;
#endif
 for(int a=0;a<p;a++)for(int b=0;b<p;b++)for(int c=0;c<p;c++)
  for(int d=0;d<p;d++)for(int e=0;e<p;e++)if(!m(a+b*d+c*e))allowed[a][b][c].set(d*p+e);
 ifstream f(argv[1]);int n;assert(f>>n);
 for(int j=0;j<n;j++){
  Raw base;f>>base.id>>base.old;
  V C(7);for(int&x:C)f>>x;
  for(int x:C)f>>base.W[x];for(int x:C)f>>base.G[x];for(int x:C)f>>base.L[x];
  if(!mode&&base.id!=3)continue; // sole projected cofactor-tail survivor
  P ref{};ref.fill(-1);
  for(int i=1;i<7;i++){base.x[i]=C[i];ref[C[i]]=i;}
  base.x[0]=base.x[7]=1;ref[1]=7;
  C.insert(C.begin(),0);
  for(size_t i=0;i<C.size();i++)for(size_t j=i;j<C.size();j++){
   int a=C[i],b=C[j];if(a==1&&b==1)continue; // only reflected 0 supported in Z*
   if(mode&&a!=0&&b!=0)continue;
   Raw s=base;s.x[8]=a;s.x[9]=b;
   for(int k=0;k<N;k++)s.y[k]=m(1-s.x[k]);
   s.d1[8]=1;s.d2[9]=1;
   if(a)s.d1[ref[a]]=12;
   if(b)s.d2[ref[b]]=12;
   for(int i=1;i<8;i++){int x=s.x[i];s.wbase[i]=s.W[x];s.vb[i]=s.G[x];}
   for(int wf=1;wf<p;wf++){
    if(mode&&wf!=10)continue;
    s.wbase[0]=wf;s.wbase[7]=m(s.W[1]-wf);
    chooseDirt(s,a,mode);if(a!=b&&!mode)chooseDirt(s,b,mode);
   }
  }
 }
 cout<<"m7 two-line mode "<<mode<<" normalized dirt/first endpoint seeds "<<ct.setup
     <<" literal weighted square survivors "<<ct.shape<<" true first v calibrations "<<ct.first
     <<" complete physical "<<ct.complete<<'\n';
 cout<<"literal lengths:";for(auto a:ct.pass)cout<<' '<<a;cout<<'\n';
 cout<<"failed outgoing:";for(auto a:ct.fail)cout<<' '<<a;cout<<'\n';
 return ct.complete?1:0;
}
