#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using V=vector<int>;
constexpr int p=13,all=(1<<13)-1;
bool useFront=true;
int iv[p]={0,1,7,9,10,8,11,2,5,3,4,6,12};
int m(int x){int r=x%p;return r>=0?r:r+p;}
int powr(int x,int k){int z=1;for(;k;k--)z=m(z*x);return z;}
struct Mesh {
 int k,old;
 V C,W,L,G;
 array<int,p> w{},l{},g{};
};
struct Tail { int k,z,x,t,d; };
struct Ct {
 uint64_t rep=0,shape1=0,shape2=0,front1=0,front2=0,score1=0,score2=0,v1=0,v2=0,compat1=0,compat2=0;
 std::array<uint64_t,11> stop1{},stop2{};
 Ct &operator+=(const Ct &o){
 rep+=o.rep;shape1+=o.shape1;shape2+=o.shape2;front1+=o.front1;front2+=o.front2;
 score1+=o.score1;score2+=o.score2;v1+=o.v1;v2+=o.v2;compat1+=o.compat1;compat2+=o.compat2;
 for(int j=0;j<11;j++){stop1[j]+=o.stop1[j];stop2[j]+=o.stop2[j];}
 return *this;
 }
};
void show(const Ct &c){
 cout<<c.rep<<' '<<c.shape1<<' '<<c.shape2<<' '<<c.front1<<' '<<c.front2<<' '
     <<c.score1<<' '<<c.score2<<' '<<c.v1<<' '<<c.v2<<' '<<c.compat1<<' '<<c.compat2;
}
int dot(const V &a,const V &b){int z=0;for(size_t i=0;i<a.size()&&i<b.size();i++)z+=a[i]*b[i];return m(z);}
V eval(int x){return {x,m(x*x),powr(x,3),powr(x,4)};}
V integ(int x){return {m(x*x*iv[2]),m(powr(x,3)*iv[3]),m(powr(x,4)*iv[4]),m(powr(x,5)*iv[5])};}
int det4(array<V,4> a){
 int u=1;
 for(int j=0;j<4;j++){
  int i=j;while(i<4&&!a[i][j])++i;
  if(i==4)return 0;
  if(i!=j){swap(a[i],a[j]);u=-u;}
  u=m(u*a[j][j]);int d=iv[a[j][j]];
  for(int i=j+1;i<4;i++)if(a[i][j]){
   int k=m(a[i][j]*d);for(int l=j;l<4;l++)a[i][l]=m(a[i][l]-k*a[j][l]);
  }
 }
 return m(u);
}
bool projected(const Mesh &P,const Tail &T,const V &R){
 V past;
 for(auto it=R.rbegin();it!=R.rend();++it){
   int x=*it;if(x==1)continue;
   int y=m(1-x), w=m(P.w[x]*iv[P.g[x]]), wz=m(P.w[m(1-T.z)]*iv[P.g[m(1-T.z)]]);
   int f[4]={};
   for(int k=1;k<=3;k++)
     f[k]=m((w*powr(y,k+1)-wz*powr(T.z,k+1))*iv[k+1]+ (k==3?(y-T.z)*T.d:0));
   if(past.empty()){
    if(f[1]||f[2]||f[3])return false;
   }else if(past.size()==1){
    int u=past[0];if(m(f[2]-u*f[1])||m(f[3]-u*f[2]))return false;
   }else if(past.size()==2){
    int u=past[0],v=past[1];if(m(f[3]-(u+v)*f[2]+u*v*f[1]))return false;
   }else return true;
   if(P.w[x])past.push_back(y);
 }
 return true;
}
// Necessary chronological read with arbitrary tilted donor psi.
// 'variation' is the first physical h whose dirt differs from first h.
bool front(const Mesh &P,const V &X,int h,int first,int variation,bool firstClean){
 V events;
 bool seen[p]={};
 int fresh=0, when=-1;
 for(int i=0;i<10;i++){
   int x=X[i];
   if(!seen[x]){
     if(x==h)when=fresh;
     seen[x]=true;events.push_back(x);fresh++;
   }
   if(i==variation)events.push_back(h);
 }
 assert(when>=0);
 if(firstClean){
   // Before the first dirt, two distinct clean-clock debuts would fail.
   if(when!=0 || events[1]!=h)return false;
 }else if(when>=2)return false;
 int z,r,s;
 if(firstClean){z=h;r=events[2];s=events[3];}
 else if(when==0){z=events[1];r=events[2];s=events[3];}
 else {z=events[0];r=events[2];s=events[3];}
 assert(z!=r&&z!=s&&r!=s&&z!=1&&r!=1&&s!=1);
 assert(P.l[z]&&P.l[r]&&P.l[s]);
 V a=integ(z),b=integ(r),c=integ(s);
 for(int i=0;i<4;i++){
   b[i]=m(b[i]*iv[P.l[r]]-a[i]*iv[P.l[z]]);
   c[i]=m(c[i]*iv[P.l[s]]-a[i]*iv[P.l[z]]);
 }
 return det4({eval(z),eval(r),b,c})==0;
}
// For each actual raw reverse row, solve over the six true observers.
// Last RHS is a global scalar multiple of (y-b)v. Carry this as an
// extra symbolic column to intersect the exact allowed global scalars.
int fitRow(array<array<int,12>,6> A,int n){
 int row=0;
 for(int j=0;j<n;j++){
  int i=row;while(i<6&&!A[i][j])i++;
  if(i==6)continue;
  swap(A[i],A[row]);int s=iv[A[row][j]];
  for(int k=j;k<n+2;k++)A[row][k]=m(A[row][k]*s);
  for(i=row+1;i<6;i++)if(A[i][j]){
   int b=A[i][j];for(int k=j;k<n+2;k++)A[i][k]=m(A[i][k]-b*A[row][k]);
  }
  row++;
 }
 int mask=all;
 for(int i=row;i<6;i++){
  int b=A[i][n],d=A[i][n+1];
  if(d)mask&=1<<m(-b*iv[d]);
  else if(b)return 0;
 }
 return mask;
}
struct Seed {
 V X,D,W;
 int r, h,u, i1,i2, beta;
};
void printV(const V&a){for(int x:a)cout<<' '<<x;cout<<'\n';}
void test(const Mesh &P,const Tail &T,const Seed&S,Ct &ct,bool triple){
 int r=S.r, h=S.h, u=S.u, a=m(1-u), b=T.z;
 assert(S.W[r]&&r<9);
 int rz=m(P.w[m(1-b)]*iv[P.g[m(1-b)]]);
 int xi=m(-a*rz*powr(b,2)*iv[4]);assert(xi);
 V U(10),VV(10),Y(10);
 for(int j=0;j<10;j++)Y[j]=m(1-S.X[j]);
 int ur=m(-a*a*iv[2]*S.W[r]);assert(ur);
 U[r]=ur;
 if(!triple){
   int sec=static_cast<int>(find(S.X.begin(),S.X.end(),u)-S.X.begin());assert(sec<r);
   U[sec]=m(-ur);
 }
 int h1=S.i1,h2=S.i2,d1=S.D[h1],d2=S.D[h2];assert(d1!=d2);
 if(triple){
   U[h1]=m((S.D[r]-d2)*ur*iv[m(d2-d1)]);
   U[h2]=m((d1-S.D[r])*ur*iv[m(d2-d1)]);
 }
 for(int x:P.C){
   int q=m(xi*P.g[x]);
   if(x==h){
     // For triple r, v_r=0. At the two reference rows solve
     // v1+v2=q and d1*v1+d2*v2=0.
     VV[h1]=m(d2*q*iv[m(d2-d1)]);
     VV[h2]=m(-d1*q*iv[m(d2-d1)]);
   }else{
     int f=static_cast<int>(find(S.X.begin(),S.X.end(),x)-S.X.begin());
     VV[f]=q;
   }
 }
 assert(!VV[r]&&dot(U,S.D)==0&&dot(VV,S.D)==0);
 for(int i=9;i>r;i--) if(VV[i])return;
 int j=9;while(j>=0&&!VV[j])j--;if(j<0||Y[j]!=b)return;
 if(triple)ct.v2++;else ct.v1++;
 int beta=m(-2+4*b*iv[m(3*a)]);
 int d=m(T.d*iv[xi]);int c=m(b*b*iv[a]-2*a-d*b);
 int mask=all;
 for(int i=9;i>=0&&mask;i--){
   int n=9-i, y=Y[i], w=S.W[i],e=U[i],v=VV[i];
   array<array<int,12>,6>A{};
   for(int j=9;j>i;j--){
    int k=9-j,z=Y[j],q=S.W[j];
    A[0][k]=q;A[1][k]=m(z*q);A[2][k]=m(z*z*q);A[3][k]=m(z*z*z*q);
    A[4][k]=U[j];A[5][k]=VV[j];
   }
   A[0][n]=m(y*w);
   A[1][n]=m(y*y*w*iv[2]+e);
   A[2][n]=m(powr(y,3)*w*iv[3]+2*a*iv[3]*e+beta*v);
   A[3][n]=m(powr(y,4)*w*iv[4]+a*a*iv[2]*e+(c+d*y)*v);
   A[4][n]=v;
   A[5][n+1]=m((y-b)*v);
   mask&=fitRow(A,n);
   if(!mask){(triple?ct.stop2:ct.stop1)[n]++;return;}
 }
 if(triple)ct.compat2++;else ct.compat1++;
 if(ct.compat1+ct.compat2>4)return;
 cout<<"possible actual low rows "<<P.k<<' '<<T.z<<' '<<T.x<<' '<<T.t<<' '<<T.d<<' '
     <<a<<' '<<r<<' '<<h1<<' '<<h2<<' '<<mask<<'\n';
 printV(S.X);printV(S.D);printV(S.W);printV(U);printV(VV);
}
void score(const Mesh &P,const Tail&T,Seed S,Ct &ct,bool triple){
 if(!triple){
   int i=S.i1,j=S.i2,r=S.r;
   int d=S.D[i],e=S.D[j];
   S.W[i]=d?0:P.w[S.h];S.W[j]=e?0:P.w[S.h];
   int l=static_cast<int>(find(S.X.begin(),S.X.end(),S.u)-S.X.begin());
   for(int t=1;t<p;t++){
     S.W[l]=m(P.w[S.u]-t);S.W[r]=t;ct.score1++;test(P,T,S,ct,false);
   }
 }else{
   int u=S.u,i=S.i1,j=S.i2,r=S.r;
   int d=S.D[i],e=S.D[j],f=S.D[r];
   for(int t=1;t<p;t++){
    int v=m((P.w[u]-t)*e+f*t);int a=m(v*iv[m(e-d)]);
    S.W[i]=a;S.W[j]=m(P.w[u]-t-a);S.W[r]=t;
    if(m(a*d*d+S.W[j]*e*e+t*f*f))continue;
    ct.score2++;test(P,T,S,ct,true);
   }
 }
}
void generate(const Mesh &P,const Tail&T,const V &R,Ct &ct){
 // R is the exact representative anchor order, endpoint last.
 for(int hi=0;hi<7;hi++)for(int ui=0;ui<7;ui++){
  int h=R[hi],u=R[ui];bool triple=h==u;
  V C(R.begin(),prev(R.end()));C.push_back(u);C.push_back(1);
  for(int k=0;k<9;k++){
   V X=C;X.insert(X.begin()+k,h);
   int anchor=hi+(k<=hi),r=7+(k<=7);
   int i=min(k,anchor),j=max(k,anchor);
   assert(X[i]==h&&X[j]==h&&X[r]==u);
   bool firstClean=anchor==i; // first dirt value zero.
   if(triple && !firstClean && r<j)continue;
   if(triple && firstClean && r<j) {
     // r is another copy with the first dirt value 0, so the
     // first changed h row remains at j.
   }
   if(triple)ct.shape2++;else ct.shape1++;
   if(useFront&&!front(P,X,h,i,j,firstClean))continue;
   if(triple)ct.front2++;else ct.front1++;
   Seed S{X,V(10),V(10),r,h,u,i,j,0};
   for(int t=0;t<10;t++)S.W[t]=P.w[X[t]];
   if(!triple){
    if(firstClean){S.D[j]=1;score(P,T,S,ct,false);}
    else{
     S.D[i]=1;
     for(int d=0;d<p;d++)if(d!=1&&(!P.w[h]||!d)){
      S.D[j]=d;score(P,T,S,ct,false);
     }
    }
   }else{
    if(firstClean){
      S.D[j]=1;
      for(int d=0;d<p;d++)if(r>j||!d){S.D[r]=d;score(P,T,S,ct,true);}
    }else{
      S.D[i]=1;
      for(int d=0;d<p;d++)if(d!=1){
       S.D[j]=d;
       for(int e=0;e<p;e++){S.D[r]=e;score(P,T,S,ct,true);}
      }
    }
   }
  }
 }
}
int main(int argc,char **argv){
 if(argc>1&&string(argv[1])=="--no-front")useFront=false;
 int n,nt;assert(cin>>n>>nt);vector<Mesh>M(43);
 for(int i=0;i<n;i++){
   Mesh P;cin>>P.k>>P.old;P.C.resize(8);P.W.resize(8);P.L.resize(8);P.G.resize(8);
   for(auto v:{&P.C,&P.W,&P.L,&P.G})for(int &x:*v)cin>>x;
   for(int j=0;j<8;j++){P.w[P.C[j]]=P.W[j];P.l[P.C[j]]=P.L[j];P.g[P.C[j]]=P.G[j];}
   M[P.k]=P;
 }
 Ct allc;
 for(int ti=0;ti<nt;ti++){
  Tail T;cin>>T.k>>T.z>>T.x>>T.t>>T.d;Mesh &P=M[T.k];Ct ct;
  V R(next(P.C.begin()),P.C.end());
  do{
    V tail;
    for(auto i=R.rbegin();i!=R.rend()&&tail.size()<3;i++)if(P.w[*i])tail.push_back(m(1-*i));
    if(tail!=V{T.z,T.x,T.t})continue;
    R.push_back(1);
    if(projected(P,T,R)){ct.rep++;generate(P,T,R,ct);}
    R.pop_back();
  }while(next_permutation(R.begin(),R.end()));
  allc+=ct;
  cout<<T.k<<' '<<T.z<<' '<<T.x<<' '<<T.t<<' '<<T.d<<" : ";show(ct);cout<<endl;
 }
 cout<<"total : ";show(allc);cout<<'\n';
 cout<<"first incompatible reverse row, pair followed by triple:";for(int i=0;i<10;i++)cout<<' '<<i<<':'<<allc.stop1[i]<<','<<allc.stop2[i];cout<<'\n';
}
