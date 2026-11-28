#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using V=vector<int>;
constexpr int p=13,N=10,ALL=(1<<13)-1;
int iv[p]={0,1,7,9,10,8,11,2,5,3,4,6,12};
int m(int x){int r=x%p;return r<0?r+p:r;}
int pw(int x,int k){int z=1;for(;k;k--)z=m(z*x);return z;}
struct Mesh{int id,old;V C;array<int,p>W{},G{};};
struct Tail{int z,x,t,slope;};
struct Ct{uint64_t orders=0,physical=0,early=0,score=0,firstv=0,allowed=0;
          array<uint64_t,N>cut{};};
int fit(array<array<int,N+2>,6>A,int n){
 int j=0;
 for(int c=0;c<n&&j<6;c++){
  int i=j;while(i<6&&!A[i][c])i++;
  if(i==6)continue;
  swap(A[i],A[j]);int d=iv[A[j][c]];
  for(int l=c;l<n+2;l++)A[j][l]=m(A[j][l]*d);
  for(int k=j+1;k<6;k++)if(A[k][c]){
   int q=A[k][c];for(int l=c;l<n+2;l++)A[k][l]=m(A[k][l]-q*A[j][l]);
  }
  j++;
 }
 int r=ALL;
 for(;j<6;j++){
  int u=A[j][n],v=A[j][n+1];
  if(v)r &= 1<<m(-u*iv[v]);
  else if(u)return 0;
 }
 return r;
}
bool projected(const Mesh&M,const array<int,p>&Q,const Tail&T,const V&R){
 // Representative order R omits the endpoint during the permutation loop.
 int b=m(1-T.z),Rz=m(M.W[T.z]*iv[Q[T.z]]);
 V L;
 for(auto it=R.rbegin();it!=R.rend();++it){
  int x=*it,y=m(1-x);
  int a[4]={};
  for(int k=1;k<=3;k++)
   a[k]=m((M.W[x]*pw(y,k+1)-Q[x]*Rz*pw(b,k+1))*iv[k+1]+(k==3?Q[x]*(y-b)*T.slope:0));
  if(L.empty()){
   if(a[1]||a[2]||a[3])return false;
  }else if(L.size()==1){
   if(m(a[2]-L[0]*a[1])||m(a[3]-L[0]*a[2]))return false;
  }else if(L.size()==2){
   if(m(a[3]-(L[0]+L[1])*a[2]+L[0]*L[1]*a[1]))return false;
  }else return true;
  if(M.W[x])L.push_back(y);
 }
 return true;
}
void test(const Mesh&M,const array<int,p>&Q,const Tail&T,const V&R,int h,int r,Ct&ct){
 int b=m(1-T.z),a=m(1-h);
 int hi=static_cast<int>(find(R.begin(),R.end(),h)-R.begin());
 if(hi>=r)return; // The first physical h copy is earlier than its update.
 V X=R;X.insert(X.begin()+r,h);X.push_back(1);
 assert(X[hi]==h&&X[r]==h&&X.size()==N);
 ct.physical++;if(r==7)ct.early++;
 int Rz=m(M.W[T.z]*iv[Q[T.z]]);
 int xi=m(-a*Rz*b*b*iv[4]);assert(xi);
 array<int,N>Y{},U{},VV{},W{};
 for(int i=0;i<N;i++){
  Y[i]=m(1-X[i]);W[i]=M.W[X[i]];
  VV[i]=i==r?0:m(xi*Q[X[i]]);
 }
 int j=N-1;while(j>=0&&!VV[j])j--;
 if(j<0||Y[j]!=b)return;
 int beta=m(-2+4*b*iv[m(3*a)]);
 int d=m(T.slope*iv[xi]),c=m(b*b*iv[a]-2*a-d*b);
 for(int wr=1;wr<p;wr++){
  ct.score++;ct.firstv++;
  W[r]=wr;W[hi]=m(M.W[h]-wr);
  U[r]=m(-a*a*wr*iv[2]);U[hi]=m(-U[r]);assert(U[r]);
  int mask=ALL;
  for(int i=N-1;i>=0;i--){
   int n=N-1-i,y=Y[i],w=W[i],u=U[i],v=VV[i];
   array<array<int,N+2>,6>A{};
   for(int j=N-1;j>i;j--){
    int k=N-1-j,z=Y[j],q=W[j];
    A[0][k]=q;A[1][k]=m(z*q);A[2][k]=m(z*z*q);A[3][k]=m(z*z*z*q);
    A[4][k]=U[j];A[5][k]=VV[j];
   }
   A[0][n]=m(y*w);
   A[1][n]=m(y*y*w*iv[2]+u);
   A[2][n]=m(pw(y,3)*w*iv[3]+2*a*iv[3]*u+beta*v);
   A[3][n]=m(pw(y,4)*w*iv[4]+a*a*iv[2]*u+(c+d*y)*v);
   A[4][n]=v;
   A[5][n+1]=m((y-b)*v);
   mask &= fit(A,n);
   if(!mask){ct.cut[n]++;break;}
  }
  if(mask){
   ct.allowed++;
   if(ct.allowed<=16){
    cout<<"actual pure-D2 low continuation "<<M.id<<" h "<<h<<" r "<<r<<" W_r "<<wr<<" f mask "<<mask<<'\n';
    for(int x:X)cout<<x<<' ';cout<<'\n';
   }
  }
 }
}
int main(int argc,char**argv){
 assert(argc==3);
 ifstream fm(argv[1]),fq(argv[2]);
 int n;assert(fm>>n);vector<Mesh>M(166);
 for(int i=0;i<n;i++){
  Mesh Q;fm>>Q.id>>Q.old;
  Q.C.resize(9);for(int &x:Q.C)fm>>x;
  for(int x:Q.C)fm>>Q.W[x];for(int x:Q.C)fm>>Q.G[x];
  M[Q.id]=Q;
 }
 int ns;assert(fq>>ns);Ct q;
 uint64_t ntot=0;
 for(int i=0;i<ns;i++){
  int k,aa,bb,nt;fq>>k>>aa>>bb>>nt;const Mesh&P=M[k];
  array<int,p>Q{};
  for(int x:P.C){fq>>Q[x];assert(Q[x]==m(P.G[x]*(aa+bb*x)));}
  for(int tt=0;tt<nt;tt++){
   Tail T;fq>>T.z>>T.x>>T.t>>T.slope;ntot++;
   V R(next(P.C.begin()),P.C.end());assert(R.size()==8);
   do{
    V last;
    for(auto j=R.rbegin();j!=R.rend()&&last.size()<3;++j)if(P.W[*j])last.push_back(*j);
    if(last!=V{T.z,T.x,T.t}||!projected(P,Q,T,R))continue;
    q.orders++;
    for(int h:R){
     test(P,Q,T,R,h,8,q);
     // The sole ordinary zero of Q may be an unscored timestamp
     // between the real update and the final endpoint.
     if(!Q[R.back()]&&!P.W[R.back()])test(P,Q,T,R,h,7,q);
    }
   }while(next_permutation(R.begin(),R.end()));
  }
 }
 cout<<"pure shapes "<<ns<<" tail tuples "<<ntot<<" representative orders "<<q.orders<<'\n';
 cout<<"physical placements "<<q.physical<<" including before late zero "<<q.early<<'\n';
 cout<<"physical scored splits "<<q.score<<" compatible "<<q.allowed<<'\n';
 cout<<"first failed reverse index (zero-based):";for(auto v:q.cut)cout<<' '<<v;cout<<'\n';
 return q.allowed?1:0;
}
