#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <assert.h>
#include <gmp.h>
int main(int argc,char**argv){
 if(argc!=4)return 9;
 FILE* fp=fopen(argv[1],"r");if(!fp)return 1;int k,n;assert(fscanf(fp,"%d%d",&k,&n)==2);size_t h=1;while(h<(size_t)k)h*=2;
 mpz_t *m=malloc(2*h*sizeof(mpz_t)),*iv=malloc(h*sizeof(mpz_t)),*a=malloc(2*h*sizeof(mpz_t));uint32_t**buf=calloc(h,sizeof(uint32_t*));
 for(size_t s=0;s<2*h;s++){mpz_init(m[s]);mpz_init(a[s]);if(s<h)mpz_init(iv[s]);}
 for(size_t s=0;s<h;s++){if(s>=(size_t)k){mpz_set_ui(m[h+s],1);continue;}unsigned p;char path[1200];assert(fscanf(fp,"%u",&p)==1);mpz_set_ui(m[h+s],p);snprintf(path,sizeof(path),"%s/%u.u32",argv[2],p);FILE*f=fopen(path,"rb");assert(f);buf[s]=malloc(sizeof(uint32_t)*n);assert(fread(buf[s],sizeof(uint32_t),n,f)==(size_t)n);fclose(f);}
 fclose(fp);for(size_t s=h-1;s>0;s--){mpz_mul(m[s],m[2*s],m[2*s+1]);if(mpz_cmp_ui(m[2*s+1],1)>0){assert(mpz_invert(iv[s],m[2*s],m[2*s+1]));}}
 mpz_t t,half;mpz_inits(t,half,NULL);mpz_fdiv_q_2exp(half,m[1],1);fp=fopen(argv[3],"w");assert(fp);
 for(int j=0;j<n;j++){int nz=0;for(int i=0;i<k;i++){mpz_set_ui(a[h+i],buf[i][j]);nz|=!!buf[i][j];}
  if(!nz){fputs("0\n",fp);continue;}
  for(size_t s=h-1;s>0;s--){if(mpz_cmp_ui(m[2*s+1],1)==0){mpz_set(a[s],a[2*s]);continue;}mpz_sub(t,a[2*s+1],a[2*s]);mpz_mul(t,t,iv[s]);mpz_mod(t,t,m[2*s+1]);mpz_mul(a[s],m[2*s],t);mpz_add(a[s],a[s],a[2*s]);}
  if(mpz_cmp(a[1],half)>0)mpz_sub(a[1],a[1],m[1]);mpz_out_str(fp,16,a[1]);fputc('\n',fp);
 }
 fclose(fp);fprintf(stderr,"centered exact CRT over %d residues, %lu bits\n",k,(unsigned long)mpz_sizeinbase(m[1],2));return 0;
}
