#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef uint32_t U;typedef uint64_t V;
static U p;static V rec;static U *iv;
static U mul(U a,U b){V x=(V)a*b,q=(V)(((__uint128_t)x*rec)>>64),r=x-q*p;return r>=p?r-p:r;}
static U add(U a,U b){U s=a+b;return s>=p?s-p:s;}
static U sub(U a,U b){return a>=b?a-b:a+p-b;}
static U power(U a,U b){U s=1;while(b){if(b&1)s=mul(s,a);a=mul(a,a);b>>=1;}return s;}
int init(U pp){p=pp;rec=UINT64_MAX/p;iv=malloc(sizeof(U)*p);if(!iv)return 1;iv[1]=1;for(U i=2;i<p;i++)iv[i]=p-mul(p/i,iv[p%i]);return 0;}
static void fft(U*a,int n,U om){
 for(int i=1,j=0;i<n;i++){int m=n>>1;while(j&m){j^=m;m>>=1;}j^=m;if(i<j){U t=a[i];a[i]=a[j];a[j]=t;}}
 for(int d=2;d<=n;d*=2){U w=power(om,n/d);for(int s=0;s<n;s+=d){U z=1;for(int k=0;k<d/2;k++){U u=a[s+k],v=mul(a[s+k+d/2],z);a[s+k]=add(u,v);a[s+k+d/2]=sub(u,v);z=mul(z,w);}}}
}
void table(int n,U om,U scale,int m,int d,const U*cf,U*out){U*f=calloc(n,sizeof(U));U*pw=calloc(d+1,sizeof(U));pw[0]=1;for(int i=1;i<=d;i++)pw[i]=mul(pw[i-1],scale);for(int j=0;j<m;j++){memset(f,0,n*sizeof(U));for(int i=0;i<=d;i++)f[i]=mul(cf[j*(d+1)+i],pw[i]);fft(f,n,om);for(int k=0;k<n;k++)out[k*m+j]=f[k];}free(f);free(pw);}
static int brown(U*f,int m,U*g,int n,U*out){
 U a[20],b[20],t[20];memcpy(a,f,(m+1)*4);memcpy(b,g,(n+1)*4);if(!a[m]||!b[n])return 1;
 int d=m-n;U lc=b[n],cc=sub(0,power(lc,d));U fac=(d+1)%2?p-1:1;
 while(1){
  U i0=iv[b[n]];memcpy(t,a,(m+1)*4);for(int i=m;i>=n;i--){U v=mul(t[i],i0);for(int j=0;j<n;j++)t[i-n+j]=sub(t[i-n+j],mul(v,b[j]));}
  U ss=mul(fac,power(b[n],m-n+1));for(int i=0;i<n;i++)t[i]=mul(t[i],ss);
  int k=n-1;while(k>=0&&!t[k])k--;
  if(k<0){if(n==1){out[0]=0;return 0;}return 2;}
  if(k!=n-1)return 3;
  if(k==1){out[1]=t[0];out[2]=t[1];}
  if(k==0){out[0]=t[0];return 0;}
  fac=iv[sub(0,mul(lc,cc))];lc=t[k];cc=sub(0,lc);
  memcpy(a,b,(n+1)*4);memcpy(b,t,(k+1)*4);m=n;n=k;
 }
}
int section(const U*s,const U*g,U om,U*out){
 const int n=512;U *a=calloc(19*n,sizeof(U)),*b=calloc(15*n,sizeof(U)),*z=calloc(3*n,sizeof(U));
 for(int i=0;i<19;i++){memcpy(a+i*n,s+19*i,19*4);fft(a+i*n,n,om);}for(int i=0;i<15;i++){memcpy(b+i*n,g+16*i,16*4);fft(b+i*n,n,om);}
 U f[19],h[15],w[3];int status=0;for(int x=0;x<n;x++){
  for(int j=0;j<19;j++)f[j]=a[j*n+x];for(int j=0;j<15;j++)h[j]=b[j*n+x];status=brown(f,18,h,14,w);
  if(status)break;for(int j=0;j<3;j++)z[j*n+x]=w[j];
 }
 if(!status){for(int j=0;j<3;j++){fft(z+j*n,n,iv[om]);for(int k=0;k<n;k++)out[j*n+k]=mul(z[j*n+k],iv[n]);}}
 free(a);free(b);free(z);return status;
}
void reverse_fft(int n,U om,U*x){fft(x,n,iv[om]);for(int i=0;i<n;i++)x[i]=mul(x[i],iv[n]);}
