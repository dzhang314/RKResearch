#include <stdint.h>
#include <stdlib.h>
#include <string.h>
static uint32_t prime; static uint64_t recip;
static inline uint32_t mul(uint32_t a,uint32_t b){uint64_t x=(uint64_t)a*b;uint64_t q=(uint64_t)(((__uint128_t)x*recip)>>64),r=x-q*prime;return (uint32_t)(r>=prime?r-prime:r);}
static uint32_t pw(uint32_t a,unsigned b){uint32_t s=1;while(b){if(b&1)s=mul(s,a);a=mul(a,a);b>>=1;}return s;}
static void ft(uint32_t *u,int n,uint32_t omega){
 for(int i=1,j=0;i<n;i++){int m=n>>1;while(j&m){j^=m;m>>=1;}j^=m;if(i<j){uint32_t t=u[i];u[i]=u[j];u[j]=t;}}
 for(int d=2;d<=n;d*=2){uint32_t w=pw(omega,n/d);for(int s=0;s<n;s+=d){uint32_t z=1;for(int k=0;k<d/2;k++){uint32_t a=u[s+k],b=mul(u[s+k+d/2],z),v=a+b,t=a+prime-b;u[s+k]=v>=prime?v-prime:v;u[s+k+d/2]=t>=prime?t-prime:t;z=mul(z,w);}}}
}
static long deg(uint32_t*a,int n){while(n>=0&&!a[n])n--;return n;}
static uint32_t res(uint32_t*a,int m,uint32_t*b,int n){int i,j;uint32_t s=1;
 int mm=deg(a,m),nn=deg(b,n);if(mm<0||nn<0||(mm<m&&nn<n))return 0;
 if(mm<m){s=pw(b[n],m-mm);if(((m-mm)&n)&1)s=prime-s;m=mm;}
 if(nn<n){s=mul(s,pw(a[m],n-nn));n=nn;}
 if(m<n){if((m&n)&1)s=prime-s;uint32_t*t=a;a=b;b=t;int d=m;m=n;n=d;}
 while(n>0){uint32_t c=b[n],ic=pw(c,prime-2);if((m&n)&1)s=prime-s;for(i=m;i>=n;i--){if(!a[i])continue;uint32_t f=mul(a[i],ic);for(j=0;j<=n;j++){uint32_t z=a[i-n+j]+prime-mul(f,b[j]);a[i-n+j]=z>=prime?z-prime:z;}}
 int k=deg(a,n-1);if(k<0)return 0;s=mul(s,pw(c,m-k));m=n;n=k;uint32_t*t=a;a=b;b=t;}
 return mul(s,pw(b[0],m));}
int norm(int p,int primitive,int n,int dg,int dv,uint32_t*D,int eg,int ev,uint32_t*E,uint32_t*out){
 prime=p;recip=UINT64_MAX/prime;uint32_t om=pw(primitive,(p-1)/n);if(pw(om,n/2)==1||pw(om,n)!=1)return 1;
 uint32_t *A=calloc((dv+1)*n,sizeof(*A)), *B=calloc((ev+1)*n,sizeof(*B));for(int j=0;j<=dv;j++){memcpy(A+j*n,D+j*(dg+1),sizeof(*A)*(dg+1));ft(A+j*n,n,om);}for(int j=0;j<=ev;j++){memcpy(B+j*n,E+j*(eg+1),sizeof(*B)*(eg+1));ft(B+j*n,n,om);}
 uint32_t *a=malloc((dv+ev+2)*sizeof(*a)),*b=a+dv+1;for(int k=0;k<n;k++){for(int j=0;j<=dv;j++)a[j]=A[j*n+k];for(int j=0;j<=ev;j++)b[j]=B[j*n+k];out[k]=res(a,dv,b,ev);}
 ft(out,n,pw(om,p-2));uint32_t ni=pw(n,p-2);for(int k=0;k<n;k++)out[k]=mul(out[k],ni);free(a);free(A);free(B);return 0;}
