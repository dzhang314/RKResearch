#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using V=vector<int>;
constexpr int p=13,N=10;
int I[p]={0,1,7,9,10,8,11,2,5,3,4,6,12};
int m(int x){int r=x%p;return r<0?r+p:r;}
int pw(int x,int n){int a=1;while(n-- >0)a=m(a*x);return a;}
struct Seed {
 int mode,old;
 array<int,N>x{},y{},w{},u{},d{};
};
struct Ct{
 uint64_t num=0,start=0,first2=0,anchor=0;
 array<uint64_t,11> pass{},fail{};
};
array<Ct,2> cnt;
struct State{
 array<int,N> u{};
 array<int,p> G{},H{},J{},M{};
};
int line(int a,int A,int b,int B,int x){
 return m(A+(x-a)*(B-A)*I[m(b-a)]);
}
int quadratic(int a,int A,int b,int B,int c,int C,int x){
 return m(A*(x-b)*(x-c)*I[m((a-b)*(a-c))]+B*(x-a)*(x-c)*I[m((b-a)*(b-c))]+C*(x-a)*(x-b)*I[m((c-a)*(c-b))]);
}
bool fit(const Seed&s,const State&t,const V &P,int j){
 int n=P.size(),y=s.y[j],w=s.w[j],u=t.u[j];
 array<array<int,10>,6>A{};
 for(int k=0;k<n;k++){
  int i=P[k],x=s.y[i],ww=s.w[i],ee=t.u[i];
  A[0][k]=ww;A[1][k]=m(x*ww);A[2][k]=m(x*x*ww);A[3][k]=m(x*x*x*ww);
  A[4][k]=ee;A[5][k]=m(x*ee);
 }
 A[0][n]=m(y*w);
 A[1][n]=m(y*y*I[2]*w+u);
 A[2][n]=m(pw(y,3)*I[3]*w+t.G[y]*u);
 A[3][n]=m(pw(y,4)*I[4]*w+t.J[y]*u);
 A[4][n]=m(t.H[y]*u);
 A[5][n]=m(t.M[y]*u);
 int r=0;
 for(int k=0;k<n&&r<6;k++){
  int i=r;while(i<6&&!A[i][k])i++;
  if(i==6)continue;
  swap(A[i],A[r]);int f=I[A[r][k]];
  for(int l=k;l<=n;l++)A[r][l]=m(A[r][l]*f);
  for(int i=r+1;i<6;i++)if(A[i][k]){
   int c=A[i][k];for(int l=k;l<=n;l++)A[i][l]=m(A[i][l]-c*A[r][l]);
  }
  r++;
 }
 for(int i=r;i<6;i++)if(A[i][n])return false;
 return true;
}
uint64_t shown=0;
int id=0;
void next(const Seed &s,const State&t,V &order,int mask){
 int n=order.size();auto &q=cnt[s.mode];
 q.pass[n]++;
 if(n==N){
   if(shown<64){
    cout<<"possible actual grade-four literal prefix "<<id<<" mode "<<s.mode<<'\n';
    for(auto j:order)cout<<s.y[j]<<' ';cout<<'\n';
    for(auto j:order)cout<<s.w[j]<<' ';cout<<'\n';
    for(auto j:order)cout<<t.u[j]<<' ';cout<<'\n';
    for(auto j:order)cout<<s.d[j]<<' ';cout<<'\n';
    shown++;
   }
   return;
 }
 for(int j=1;j<N;j++)if(!(mask&(1<<j))){
  if(!fit(s,t,order,j)){q.fail[n]++;continue;}
  order.push_back(j);next(s,t,order,mask|(1<<j));order.pop_back();
 }
}
void solve(const Seed &s){
 auto &q=cnt[s.mode];q.num++;
 int inactive=-1;
 for(int j=1;j<N;j++)if(!s.u[j]){assert(inactive<0);inactive=j;}
 for(int i=1;i<N;i++)if(s.u[i]&&s.w[i]){
  q.start++;
  int a=s.y[i],aw=s.w[i],f=m(-a*a*I[2]*aw*I[s.u[i]]);
  State t;
  for(int j=0;j<N;j++)t.u[j]=m(f*s.u[j]);
  int ua=t.u[i];
  for(int j=1;j<N;j++)if(j!=i&&s.u[j]){
   q.first2++;
   int b=s.y[j],bw=s.w[j],ub=t.u[j];
   int sb=m(b*b*I[2]*bw+ub);
   int Hb=m(-a*I[2]*sb*I[ub]);
   int Gb=m((a*sb-pw(b,3)*I[3]*bw)*I[ub]);
   int Jb=m((a*a*sb-pw(b,4)*I[4]*bw)*I[ub]);
   int Nb=m(a*Hb),Ga=m(2*a*I[3]),Ja=m(a*a*I[2]);
   for(int y=0;y<p;y++){t.G[y]=line(a,Ga,b,Gb,y);t.H[y]=line(a,0,b,Hb,y);}
   for(int k=1;k<N;k++)if(k!=i&&k!=j&&s.u[k]){
    int c=s.y[k],cw=s.w[k],uc=t.u[k];
    int S=m(c*c*I[2]*cw+uc);
    int T=m(pw(c,3)*I[3]*cw+t.G[c]*uc);
    int U=m(t.H[c]*uc);
    int lA=0,lB=0,ka=0,kb=0;
    if(bw){
     // weighted K taps into the only two ordinary nominal donors
     lA=m((b*S-T)*I[m(b-a)]*I[a]);
     lB=m((T-a*S)*I[m(b-a)]*I[b]);
     ka=m(lA*I[aw]);kb=m(lB*I[bw]);
     if(m(ka*ua+kb*ub)!=U)continue;
    }else{
     lA=m(S*I[a]);ka=m(lA*I[aw]);
     if(m(a*S)!=T)continue;
     kb=m((U-ka*ua)*I[ub]);
    }
    int Jc=m((a*a*a*lA+b*b*b*lB-pw(c,4)*I[4]*cw)*I[uc]);
    int Nc=m((a*ka*ua+b*kb*ub)*I[uc]);
    for(int y=0;y<p;y++){
     t.J[y]=quadratic(a,Ja,b,Jb,c,Jc,y);
     t.M[y]=quadratic(a,0,b,Nb,c,Nc,y);
    }
    q.anchor++;
    V basic={0,i,j,k};
    for(int nullPlace=-1;nullPlace<3;nullPlace++){
     V order=basic;
     if(nullPlace>=0){
      if(inactive<0||s.w[inactive])continue;
      // During the first three active-anchor computations a
      // sole inactive ordinary predecessor must have w=u=0.
      order.insert(order.begin()+nullPlace+1,inactive);
     }
     V pre;pre.push_back(0);int mask=1;
     for(int r=1;r<static_cast<int>(order.size());r++){
       // This replay still retains the actual zero-weight
       // physical column wherever it occurs.
       assert(fit(s,t,pre,order[r]));
       mask|=1<<order[r];pre.push_back(order[r]);
     }
     next(s,t,order,mask);
    }
   }
  }
 }
}
int main(){
 int n;assert(cin>>n);assert(n==480);
 for(id=0;id<n;id++){
  Seed s;cin>>s.mode>>s.old;
  for(auto t:{&s.x,&s.w,&s.u,&s.d})for(auto &a:*t)cin>>a;
  for(int j=0;j<N;j++)s.y[j]=m(1-s.x[j]);
  assert(!s.y[0]&&s.w[0]&&!s.u[0]);
  solve(s);
 }
 for(int i=0;i<2;i++){
  const auto&q=cnt[i];cout<<"mode "<<i<<" seeds "<<q.num<<" first "<<q.start<<" second "<<q.first2<<" third "<<q.anchor<<'\n';
  cout<<"pass lengths:";for(auto a:q.pass)cout<<' '<<a;cout<<'\n';
  cout<<"fail outgoing:";for(auto a:q.fail)cout<<' '<<a;cout<<'\n';
 }
}
