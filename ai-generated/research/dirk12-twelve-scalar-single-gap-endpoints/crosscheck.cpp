#include <cstdio>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <map>
#include <cassert>
#include <cmath>
using namespace std;
const int M=1200;
int N,n[M],d[M],deg[M],T,U;
long long coef[10]; // k=2..11
unsigned char edge[M][M];
int bag[9][M],ids[10],st[8][10];long long total,passed;
map<int,pair<long long,long long>> hist;
FILE* OUT;
int strip(int x){for(int p:{2,3,5,7,11})while(x%p==0)x/=p;return x;}
void recurse(int level,int n0){
 int need=8-level; auto *s=bag[level];
 if(n0<need)return;
 if(need==1){total+=n0;long long a=0,b=0;for(int i=0;i<10;i++){a+=st[level][i];b+=(i+1)*st[level][i];} a%=T;b%=T;
  for(int j=0;j<n0;j++){int v=s[j];if((b*n[U]*d[v]+a*d[U]*n[v])%T==0){ids[9]=v;uint16_t rec[10]; for(int i=0;i<10;i++)rec[i]=ids[i];if(OUT)fwrite(rec,sizeof rec,1,OUT);passed++;}}
  return;
 }
 for(int i=0;i<=n0-need;i++){int v=s[i];auto *t=bag[level+1];int nt=0;for(int k=i+1;k<n0;k++)if(edge[v][s[k]])t[nt++]=s[k];if(nt<need-1)continue;
  ids[2+level]=v;for(int k=0;k<10;k++)st[level+1][k]=(int)(1LL*st[level][k]*(1LL*n[U]*d[v]*(k+1)+1LL*d[U]*n[v])%T);
  recurse(level+1,nt);
 }
}
int main(int argc,char** argv){
 if(argc>1){OUT=fopen(argv[1],"wb");assert(OUT);}
 assert(scanf("%d",&N)==1);for(int i=0;i<N;i++)assert(scanf("%d %d",&n[i],&d[i])==2);
 for(int k=0;k<10;k++)assert(scanf("%lld",&coef[k])==1);
 for(int i=0;i<N;i++)for(int j=0;j<i;j++)edge[i][j]=edge[j][i]=(strip(n[i]*d[j]-n[j]*d[i])==1);
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
  if(edge[i][j])continue;
  T=strip(n[j]*d[i]-n[i]*d[j]);
  for(int w=0;w<2;w++){int nt=0;U=w?j:i;int v=w?i:j;
   for(int k=0;k<N;k++)if(edge[i][k]&&edge[j][k] && (n[U]>0 ? n[k]<d[k] : n[k]>d[k]))bag[0][nt++]=k;
   if(nt<8)continue;ids[0]=U;ids[1]=v;
   for(int k=0;k<10;k++)st[0][k]=(int)((((1LL*(k+1)*(k+2)*coef[k])%T)*(1LL*n[U]*(k+1)+d[U]))%T);
   long long u=total,v0=passed;recurse(0,nt);if(total>u){hist[T].first+=total-u;hist[T].second+=passed-v0;}
  }
 }
 printf("mesh %lld paid %lld different outside parts %ld\n",total,passed,long(hist.size()));
 for(auto &x:hist)printf("%d %lld %lld\n",x.first,x.second.first,x.second.second);
 if(OUT)fclose(OUT);
}
