#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <flint/flint.h>
#include <flint/nmod_poly.h>
#include <flint/nmod_poly_mat.h>
#include <flint/nmod_poly_factor.h>
#include <flint/fq_nmod.h>
#include <flint/fq_nmod_mat.h>
static ulong p;
static void readmat(nmod_poly_mat_t A,const char *path){
 FILE*f=fopen(path,"r");long n,deg;ulong pp;fscanf(f,"%ld%ld%lu",&n,&deg,&pp);if(pp!=p)exit(1);
 nmod_poly_mat_init(A,n,n,p);
 for(long i=0;i<n;i++){int count;fscanf(f,"%d",&count);for(int j=0;j<count;j++){int c,len;fscanf(f,"%d%d",&c,&len);for(int k=0;k<len;k++){ulong x;fscanf(f,"%lu",&x);if(x)nmod_poly_set_coeff_ui(nmod_poly_mat_entry(A,i,c),k,x);}}}
 fclose(f);
}

int main(int argc,char **argv){
 if(argc<4)return 1;
 p=strtoul(argv[2],NULL,10);
 if(!strcmp(argv[1],"det")){
   nmod_poly_mat_t A;readmat(A,argv[3]);
   nmod_poly_t q;nmod_poly_init(q,p);nmod_poly_mat_det(q,A);
   nmod_poly_fprint(stdout,q);fputc('\n',stdout);
   return 0;
 }
 if(strcmp(argv[1],"rank")||argc<5)return 1;
 // Factor the supplied residue polynomial, skip endpoint factors and
 // require full column rank of the stacked square matrices at every
 // other irreducible factor. This avoids any restriction to F_p roots.
 FILE *f=fopen(argv[3],"r");long len;
 if(!f||fscanf(f,"%ld",&len)!=1)return 1;
 nmod_poly_t G;nmod_poly_init(G,p);
 for(long i=0;i<len;i++){ulong c;fscanf(f,"%lu",&c);nmod_poly_set_coeff_ui(G,i,c);}fclose(f);
 int copies=argc-4;
 nmod_poly_mat_struct *A=malloc(copies*sizeof(nmod_poly_mat_struct));
 for(int j=0;j<copies;j++)readmat(A+j,argv[j+4]);
 long n=nmod_poly_mat_ncols(A);
 nmod_poly_factor_t fac;nmod_poly_factor_init(fac);nmod_poly_factor(fac,G);
 long checked=0;
 for(long i=0;i<fac->num;i++){
   nmod_poly_struct *q=fac->p+i;
   if(nmod_poly_degree(q)==1&&(!nmod_poly_evaluate_nmod(q,0)||!nmod_poly_evaluate_nmod(q,1)))continue;
   fq_nmod_ctx_t ctx;fq_nmod_ctx_init_modulus(ctx,q,"z");
   fq_nmod_mat_t M;fq_nmod_mat_init(M,copies*n,n,ctx);
   for(int j=0;j<copies;j++)for(long a=0;a<n;a++)for(long b=0;b<n;b++)
     fq_nmod_set_nmod_poly(fq_nmod_mat_entry(M,j*n+a,b),nmod_poly_mat_entry(A+j,a,b),ctx);
   long rank=fq_nmod_mat_rank(M,ctx);
   printf("extension degree %ld rank %ld\n",nmod_poly_degree(q),rank);fflush(stdout);
   if(rank!=n)return 3;
   checked++;fq_nmod_mat_clear(M,ctx);fq_nmod_ctx_clear(ctx);
 }
 printf("proper factors checked: %ld\n",checked);return 0;
}
