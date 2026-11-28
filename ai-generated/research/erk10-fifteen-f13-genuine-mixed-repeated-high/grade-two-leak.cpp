#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using V=vector<int>;
constexpr int p=13,N=10;
int I[p]={0,1,7,9,10,8,11,2,5,3,4,6,12};
int m(int x){int r=x%p;return r<0?r+p:r;}
int pw(int x,int n){int z=1;while(n-->0)z=m(z*x);return z;}
using Col=array<int,6>;
using Raw=array<int,N>;
struct Mesh{int id,old;vector<int>C;array<int,p>W{},G{};};
struct Seed{int mesh,h,old;Raw X,Y,W,U;};
struct Ct{
 uint64_t inputs=0,dual=0,first=0;
 array<uint64_t,N+1>pass{},fail{},rank{};
 uint64_t completions=0,freeEffect=0;
 map<int,uint64_t>support;
} ct;
struct State{
 int len=1;
 array<int,3>Y{},G{},H{},J{},N0{};
 Raw U{};
};
int dot(const Raw&a,const Raw&b){int r=0;for(int i=0;i<N;i++)r+=a[i]*b[i];return m(r);}
bool square(const Seed&s,const Raw&d){
 int p=0,q=0;
 for(int i=0;i<N;i++){int v=m(s.W[i]*d[i]*d[i]);p+=v;q+=v*s.X[i];}
 return !m(p)&&!m(q);
}
int possibleDirt(const Seed&s,Raw&out){
 array<Raw,N>A;
 for(int i=0;i<N;i++){
  int x=s.X[i];
  for(int k=0;k<6;k++)A[k][i]=m(s.W[i]*pw(x,k));
  for(int k=0;k<4;k++)A[6+k][i]=m(s.U[i]*pw(x,k));
 }
 V piv,free;
 for(int j=0;j<N;j++){
  int k=piv.size(),i=k;while(i<N&&!A[i][j])i++;
  if(i==N){free.push_back(j);continue;}
  swap(A[i],A[k]);int v=I[A[k][j]];
  for(int n=j;n<N;n++)A[k][n]=m(A[k][n]*v);
  for(i=0;i<N;i++)if(i!=k&&A[i][j]){
   int d=A[i][j];for(int n=j;n<N;n++)A[i][n]=m(A[i][n]-d*A[k][n]);
  }
  piv.push_back(j);
 }
 ct.rank[piv.size()]++;
 if(free.empty())return 0;
 // The finite search requires only existence of a nonzero direction.
 // Every actual direction is represented by a projective coefficient.
 assert(free.size()<=3);
 vector<Raw>K;
 for(int j:free){
  Raw d{};d[j]=1;
  for(size_t k=0;k<piv.size();k++)d[piv[k]]=m(-A[k][j]);
  K.push_back(d);
 }
 for(size_t i=0;i<K.size();i++){
  int end=1;for(size_t j=i+1;j<K.size();j++)end*=p;
  for(int a=0;a<end;a++){
   Raw v=K[i];int q=a;
   for(size_t j=i+1;j<K.size();j++){
    int c=q%p;q/=p;for(int k=0;k<N;k++)v[k]=m(v[k]+c*K[j][k]);
   }
   if(square(s,v)){
    out=v;assert(any_of(v.begin(),v.end(),[](int t){return t!=0;}));
    return count_if(v.begin(),v.end(),[](int t){return t!=0;});
   }
  }
 }
 return 0;
}
int interp(const array<int,3>&Y,const array<int,3>&V,int d,int x){
 int y=0;
 for(int i=0;i<d;i++){
  int a=V[i];
  for(int j=0;j<d;j++)if(i!=j)a=m(a*(x-Y[j])*I[m(Y[i]-Y[j])]);
  y+=a;
 }
 return m(y);
}
inline void red(Col &a,const Col &b,int v){
 if(v)for(int i=0;i<6;i++)a[i]=m(a[i]-v*b[i]);
}
// Obtain the entire affine set of true six-component readouts with
// the prescribed coordinates. The actual columns are never pooled.
struct AF{bool ok=true;Col at{};vector<Col>ker;};
AF effects(const array<Col,N>&C,int pred,const Col &target,int fixed){
 V ids;vector<Col>Bs,ker;
 for(int i=0;i<N;i++)if((pred>>i)&1){
  Col v=C[i];
  for(size_t j=0;j<Bs.size();j++)red(v,Bs[j],v[ids[j]]);
  int j=0;while(j<6&&(!(fixed>>j&1)||!v[j]))j++;
  if(j==6){
   if(any_of(v.begin(),v.end(),[](int t){return t!=0;}))ker.push_back(v);
   continue;
  }
  int d=I[v[j]];
  ids.push_back(j);
  for(auto &x:v)x=m(x*d);
  Bs.push_back(v);
 }
 Col rem=target,out=target;
 for(size_t i=0;i<Bs.size();i++)red(rem,Bs[i],rem[ids[i]]);
 for(int i=0;i<6;i++){
  if(fixed>>i&1){if(rem[i])return AF{false,{},{}};}
  else out[i]=m(-rem[i]);
 }
 return {true,out,ker};
}
void dfs(const Seed&,const Raw&,const State&,const array<Col,N>&,V&,int);
void go(const Seed&S,const Raw&D,const State&st,const array<Col,N>&cols,
        V &R,int mask,int j,int tag,const Col&v){
 State next=st;
 if(tag){
  int k=st.len;
  assert(k<=2&&st.U[j]&&k==tag);
  int y=S.Y[j],w=S.W[j],u=st.U[j];
  next.Y[k]=y;next.len=k+1;
  next.G[k]=m((v[2]-pw(y,3)*w*I[3])*I[u]);
  next.H[k]=m(v[4]*I[u]);
  next.J[k]=m((v[3]-pw(y,4)*w*I[4])*I[u]);
  next.N0[k]=m(v[5]*I[u]);
 }
 R.push_back(j);dfs(S,D,next,cols,R,mask|(1<<j));R.pop_back();
}
void dfs(const Seed&S,const Raw&D,const State&st,const array<Col,N>&cols,V&R,int mask){
 int n=R.size();ct.pass[n]++;
 if(n==N){
  ct.completions++;
  if(ct.completions<=16){
   cout<<"complete actual low continuation mesh "<<S.mesh<<" repeated "<<S.h<<'\n';
   for(const auto &q:{S.X,S.W,st.U,D}){
    for(int i:R)cout<<q[i]<<' ';cout<<'\n';
   }
  }
  return;
 }
 for(int j=1;j<N;j++)if(!(mask>>j&1)){
  int y=S.Y[j],w=S.W[j],u=st.U[j],k=st.len;
  Col z={m(y*w),m(y*y*w*I[2]+u),m(pw(y,3)*w*I[3]),m(pw(y,4)*w*I[4]),0,0};
  int f=63,tag=0;
  int ind=0;while(ind<k && st.Y[ind]!=y)ind++;
  if(!u){} // A zero-u row still has all six literal required reads.
  else if(ind<k){
   z[2]=m(z[2]+st.G[ind]*u);z[3]=m(z[3]+st.J[ind]*u);
   z[4]=m(st.H[ind]*u);z[5]=m(st.N0[ind]*u);
  }else if(k==1){
   // The second distinct active ordinates fix previously unknown
   // affine/quadratic values by literal nominal and defect readouts.
   tag=1;f=3;z[2]=z[3]=0;
  }else{
   z[2]=m(z[2]+interp(st.Y,st.G,2,y)*u);
   z[4]=m(interp(st.Y,st.H,2,y)*u);
   if(k==2){tag=2;f=23;z[3]=0;}
   else{
    z[3]=m(z[3]+interp(st.Y,st.J,3,y)*u);
    z[5]=m(interp(st.Y,st.N0,3,y)*u);
   }
  }
  AF af=effects(cols,mask,z,f);
  if(!af.ok){ct.fail[n]++;continue;}
  // Kernel variants are not ignored if a raw column happened to have
  // a reading invisible to the earlier known subset.
  if(af.ker.empty()){go(S,D,st,cols,R,mask,j,tag,af.at);continue;}
  ct.freeEffect++;
  // Enumerating each basis vector through the six-dimensional image
  // is sufficient; this branch in fact never occurs in the replay.
  assert(af.ker.size()<=4);
  int q=1;for(size_t l=0;l<af.ker.size();l++)q*=p;
  for(int t=0;t<q;t++){
   Col a=af.at;int b=t;
   for(const auto &v:af.ker){int c=b%p;b/=p;for(int l=0;l<6;l++)a[l]=m(a[l]+c*v[l]);}
   go(S,D,st,cols,R,mask,j,tag,a);
  }
 }
}
void begin(const Seed&s,const Raw&d){
 int null=-1;
 for(int i=1;i<N;i++)if(!s.U[i]){assert(null<0);null=i;}
 for(int i=1;i<N;i++)if(s.U[i]&&s.W[i]&&s.Y[i]){
  ct.first++;
  int a=s.Y[i],sig=m(-a*a*I[2]*s.W[i]*I[s.U[i]]);
  State st;st.Y[0]=a;st.G[0]=m(2*a*I[3]);st.J[0]=m(a*a*I[2]);
  array<Col,N>obs;
  for(int j=0;j<N;j++){
   int y=s.Y[j],w=s.W[j],u=m(sig*s.U[j]);st.U[j]=u;
   obs[j]={w,m(y*w),m(y*y*w),m(y*y*y*w),u,m(y*u)};
  }
  V R{0,i};dfs(s,d,st,obs,R,1|(1<<i));
  if(null>=0&&(!s.W[null]||!s.Y[null])){
   R={0,null,i};dfs(s,d,st,obs,R,1|(1<<i)|(1<<null));
  }
 }
}
void test(Seed &s){
 ct.inputs++;
 Raw d{};int k=possibleDirt(s,d);
 if(!k)return;
 ct.dual++;ct.support[k]++;
 begin(s,d);
}
int main(int argc,char**argv){
 assert(argc==3);
 int mode=stoi(argv[2]);assert(mode>=0&&mode<=2);
 ifstream f(argv[1]);
 int n,v;assert(f>>n>>v);
 assert(v==(mode?8:9));
 for(int j=0;j<n;j++){
  Mesh Q;Q.C.resize(v);f>>Q.id>>Q.old;
  for(auto &x:Q.C)f>>x;
  for(int x:Q.C)f>>Q.W[x];for(int x:Q.C)f>>Q.G[x];
  for(int w=1;w<p;w++){
   if(!mode)for(int t=0;t<14;t++){
    int a=t==13?0:1,b=t==13?1:t;
    Seed s{Q.id,1,Q.old};
    for(int i=0;i<v;i++){
     int x=Q.C[i];s.X[i]=x;s.Y[i]=m(1-x);s.W[i]=Q.W[x];s.U[i]=m(Q.G[x]*(a+b*x));
    }
    s.X[9]=1;s.Y[9]=0;s.U[9]=s.U[0];s.W[9]=m(s.W[0]-w);
    s.W[0]=w;s.U[0]=0;
    test(s);
   }else if(mode==1)for(int A=0;A<p;A++)for(int B=0;B<p;B++){
    Seed s{Q.id,1,Q.old};
    for(int i=0;i<v;i++){
     int x=Q.C[i];s.X[i]=x;s.Y[i]=m(1-x);s.W[i]=Q.W[x];s.U[i]=Q.G[x];
    }
    s.X[8]=s.X[9]=1;s.Y[8]=s.Y[9]=0;
    s.W[8]=A;s.W[9]=m(s.W[0]-w-A);
    s.U[8]=B;s.U[9]=m(s.U[0]-B);s.W[0]=w;s.U[0]=0;
    test(s);
   }else for(int h=1;h<8;h++)for(int A=0;A<p;A++)for(int B=0;B<p;B++){
    Seed s{Q.id,Q.C[h],Q.old};
    for(int i=0;i<v;i++){
     int x=Q.C[i];s.X[i]=x;s.Y[i]=m(1-x);s.W[i]=Q.W[x];s.U[i]=Q.G[x];
    }
    s.X[8]=1;s.Y[8]=0;s.W[8]=m(s.W[0]-w);s.U[8]=s.U[0];
    s.X[9]=s.X[h];s.Y[9]=s.Y[h];s.W[9]=m(s.W[h]-A);s.U[9]=m(s.U[h]-B);
    s.W[0]=w;s.U[0]=0;s.W[h]=A;s.U[h]=B;test(s);
   }
  }
 }
 cout<<"repeated-endpoint visible grade-two mode "<<mode<<" literal seeds "<<ct.inputs
     <<" actual dual square survivors "<<ct.dual
     <<" first active anchors "<<ct.first<<" complete physical "<<ct.completions<<'\n';
 cout<<"dual matrix ranks:";for(auto a:ct.rank)cout<<' '<<a;cout<<'\n';
 cout<<"first selected square witness supports:";for(auto [k,n]:ct.support)cout<<' '<<k<<':'<<n;cout<<'\n';
 cout<<"physical prefix lengths:";for(auto a:ct.pass)cout<<' '<<a;cout<<'\n';
 cout<<"failed outgoing reads:";for(auto a:ct.fail)cout<<' '<<a;cout<<'\n';
 cout<<"affine readout branches "<<ct.freeEffect<<'\n';
 return ct.completions?1:0;
}
