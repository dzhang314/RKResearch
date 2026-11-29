// Bounded deterministic candidate discovery only; every saved seed is independently reconstructed.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <algorithm>
#include <vector>
#include <tuple>
#include <string>
#include <fstream>
#include <cassert>
using namespace std;
int p;
int mod(long long x){x%=p;return x<0?x+p:x;}
int pw(int x,int e){int a=1;for(;e;e/=2,x=1LL*x*x%p)if(e%2)a=1LL*a*x%p;return a;}
int inv(int x){assert(x);return pw(x,p-2);}
int sqroot(int n){
 if(!n)return 0;if(pw(n,(p-1)/2)!=1)return -1;if(p%4==3)return pw(n,(p+1)/4);
 int q=p-1,s=0;while(q%2==0)q/=2,s++;int z=2;while(pw(z,(p-1)/2)==1)z++;
 int c=pw(z,q),x=pw(n,(q+1)/2),t=pw(n,q),m=s;
 while(t!=1){int i=0,b=t;do{b=1LL*b*b%p;i++;}while(b!=1);assert(i<m);b=pw(c,1<<(m-i-1));x=1LL*x*b%p;c=1LL*b*b%p;t=1LL*t*c%p;m=i;}return x;
}
using P=vector<int>;
void trim(P&a){while(!a.empty()&&!a.back())a.pop_back();}
P rem(P a,const P&b){int z=inv(b.back());while(a.size()>=b.size()){int q=1LL*a.back()*z%p;size_t d=a.size()-b.size();for(size_t j=0;j<b.size();j++)a[d+j]=mod(a[d+j]-1LL*q*b[j]);trim(a);}return a;}
P gcdp(P a,P b){trim(a);trim(b);while(!b.empty()){P q=rem(a,b);a=b;b=q;}return a;}
struct B{int a,b,c;};
int u[4];
B mul(B x,B y){long long z[5]={1LL*x.a*y.a,1LL*x.a*y.b+1LL*x.b*y.a,1LL*x.a*y.c+1LL*x.b*y.b+1LL*x.c*y.a,1LL*x.b*y.c+1LL*x.c*y.b,1LL*x.c*y.c};for(int i=4;i>=3;i--){int q=mod(z[i]);for(int j=0;j<3;j++)z[i-3+j]-=1LL*q*u[j];}return {mod(z[0]),mod(z[1]),mod(z[2])};}
B bp(B x,int n){B a={1,0,0};for(;n;n/=2,x=mul(x,x))if(n%2)a=mul(a,x);return a;}
int eval(int z){return mod((1LL*mod(1LL*(mod(z+u[2]))*z+u[1])*z)+u[0]);}
vector<int> roots(){
 B v=bp({0,1,0},p);if(v.a||v.b!=1||v.c)return {};
 int r=-1;
 for(int k=0;k<32&&r<0;k++){v=bp({k,1,0},(p-1)/2);P d=gcdp({u[0],u[1],u[2],1},{mod(v.a-1),v.b,v.c});
 if(d.size()==2)r=mod(-1LL*d[0]*inv(d[1]));
 if(d.size()==3)r=mod(1LL*d[1]*inv(d[2])-u[2]);}
 if(r<0)for(int i=0;i<p;i++)if(!eval(i)){r=i;break;}assert(r>=0&&!eval(r));
 int v1=mod(r+u[2]),v0=mod(1LL*r*v1+u[1]),s=sqroot(mod(1LL*v1*v1-4LL*v0));
 if(s<=0)return {};int b=mod(1LL*mod(-v1+s)*((p+1)/2)),c=mod(-v1-b);
 vector<int>a={r,b,c};sort(a.begin(),a.end());if(a[0]==a[1]||a[1]==a[2])return {};for(int z:a)assert(!eval(z));return a;
}
struct T{int i,j,x;string s;};vector<T>L[7];
int dec(const string&s){int x=0;for(char c:s)if(c!='-')x=(10LL*x+c-'0')%p;return s[0]=='-'?mod(-x):x;}
int main(int ac,char**av){if(ac!=6)return 2;int lo=atoi(av[2]),hi=atoi(av[3]),nseed=atoi(av[4]),maxt=atoi(av[5]);ifstream f(av[1]);if(!f)return 2;
 for(auto&v:L){int n;f>>n;while(n--){T t;f>>t.i>>t.j>>t.s;v.push_back(t);}}
 vector<bool>pr(hi+1,true);for(int j=2;j*j<=hi;j++)if(pr[j])for(int n=j*j;n<=hi;n+=j)pr[n]=false;
 for(p=max(17,lo);p<=hi;p++)if(pr[p]){
  for(auto&v:L)for(auto&t:v)t.x=dec(t.s);int ct=0;
  for(int t=0;t<min(p,maxt)&&ct<nseed;t++){
   int tpow[8]={1};for(int i=1;i<8;i++)tpow[i]=1LL*tpow[i-1]*t%p;
   int poly[7][6]={{0}};for(int i=0;i<7;i++)for(auto&a:L[i])poly[i][a.j]=mod(poly[i][a.j]+1LL*tpow[a.i]*a.x);
   if(!poly[3][0])continue;int ix=inv(poly[3][0]);for(int j=0;j<4;j++)u[j]=1LL*ix*poly[j][0]%p;
   auto zs=roots();if(zs.size()!=3)continue;auto node=zs;
   do{int r=zs[0],g=zs[1],h=zs[2],A[3]={};for(int i=0;i<3;i++)for(int j=5;j>=0;j--)A[i]=mod(1LL*A[i]*r+poly[4+i][j]);
    if(!A[0])continue;int z=inv(A[0]);int s=1LL*A[1]*z%p,b0=1LL*A[2]*z%p;
    int delta=sqroot(mod(1LL*s*s-4LL*b0));if(delta<=0)continue;int a=mod(1LL*mod(s+delta)*((p+1)/2)),b=mod(s-a);
    for(int rev=0;rev<2&&ct<nseed;rev++,swap(a,b)){
     int d=mod(-inv(2)),f0=mod(t-inv(9));vector<int> ns={0,1,a,b,p-2,d,f0,r,g,h};sort(ns.begin(),ns.end());if(adjacent_find(ns.begin(),ns.end())!=ns.end())continue;
     printf("%d %d %d %d %d %d %d %d %d %d\n",p,p-2,d,f0,r,g,h,a,b,t);ct++;
    }
   }while(ct<nseed&&next_permutation(zs.begin(),zs.end()));
  }if(!ct)fprintf(stderr,"no candidates %d\n",p);
 }
}
