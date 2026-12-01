/* Independent equispaced polynomial evaluation by ordinary forward differences.
   Output is values, not FFT coefficients; used with FLINT scalar resultants. */
#include <stdlib.h>
#include <stdint.h>
#include <assert.h>
void grid(uint32_t p,int pts,int deg,int cols,uint32_t*cf,uint32_t*out){
 uint32_t *v=calloc(deg+1,sizeof(*v)),*w=calloc(deg+1,sizeof(*w));assert(v&&w);
 for(int c=0;c<cols;c++){
  uint32_t *f=cf+c*(deg+1);
  for(int i=0;i<=deg;i++){uint32_t a=0;for(int j=deg;j>=0;j--)a=((uint64_t)a*i+f[j])%p;v[i]=a;}
  for(int j=0;j<=deg;j++){w[j]=v[0];for(int i=0;i<deg-j;i++)v[i]=(p+v[i+1]-v[i])%p;}
  for(int i=0;i<pts;i++){out[i*cols+c]=w[0];for(int j=0;j<deg;j++){uint32_t a=w[j]+w[j+1];w[j]=a>=p?a-p:a;}}
 }free(w);free(v);
}
