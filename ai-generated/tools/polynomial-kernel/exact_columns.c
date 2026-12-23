/* Polynomial column reduction over Q[t] using integer representatives.
 * Columns are stored with one common signed scalar denominator (their
 * leading coefficient) after reduction. Constant content is removed
 * after every row-of-coefficients operation. No polynomial factor is
 * silently divided out. The verifier checks every resulting kernel column
 * and the specialized ranks independently.
 *
 * reduce input output: column-major integer polynomial generators.
 * compose plan Q B output: slice representatives (j,i), two reduced
 * bases Q and B (B is in the integer column coordinates of Q).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <flint/flint.h>
#include <flint/fmpz.h>
#include <flint/fmpz_poly.h>
#include <flint/fmpz_poly_mat.h>
static void lead(fmpz_poly_mat_t A,slong j,slong*d,slong*pos,fmpz_t c){
 *d=-1;*pos=-1;fmpz_zero(c);
 for(slong i=0;i<fmpz_poly_mat_nrows(A);i++){slong e=fmpz_poly_degree(fmpz_poly_mat_entry(A,i,j));if(e>=*d&&e>=0){*d=e;*pos=i;fmpz_poly_get_coeff_fmpz(c,fmpz_poly_mat_entry(A,i,j),e);}}
}
static void primitive_col(fmpz_poly_mat_t A,slong j){
 fmpz_t g,c;fmpz_init(g);fmpz_init(c);
 for(slong i=0;i<fmpz_poly_mat_nrows(A);i++){
  fmpz_poly_content(c,fmpz_poly_mat_entry(A,i,j));fmpz_gcd(g,g,c);if(fmpz_is_one(g))break;
 }
 if(!fmpz_is_zero(g)&&!fmpz_is_one(g))for(slong i=0;i<fmpz_poly_mat_nrows(A);i++)fmpz_poly_scalar_divexact_fmpz(fmpz_poly_mat_entry(A,i,j),fmpz_poly_mat_entry(A,i,j),g);
 fmpz_clear(g);fmpz_clear(c);
}
static void subtract_shift(fmpz_poly_mat_t A,slong j,slong k,slong shift,const fmpz_t cj,const fmpz_t ck){
 // ck*col_j - cj*t^shift*col_k; reduce scalar factors.
 fmpz_t u,v,g;fmpz_init(u);fmpz_init(v);fmpz_init(g);fmpz_gcd(g,cj,ck);
 fmpz_divexact(u,ck,g);fmpz_divexact(v,cj,g);
 fmpz_poly_t tmp;fmpz_poly_init(tmp);
 for(slong i=0;i<fmpz_poly_mat_nrows(A);i++){
  fmpz_poly_scalar_mul_fmpz(fmpz_poly_mat_entry(A,i,j),fmpz_poly_mat_entry(A,i,j),u);
  fmpz_poly_shift_left(tmp,fmpz_poly_mat_entry(A,i,k),shift);
  fmpz_poly_scalar_mul_fmpz(tmp,tmp,v);
  fmpz_poly_sub(fmpz_poly_mat_entry(A,i,j),fmpz_poly_mat_entry(A,i,j),tmp);
 }
 primitive_col(A,j);
 fmpz_poly_clear(tmp);fmpz_clear(u);fmpz_clear(v);fmpz_clear(g);
}
static int reduce_basis(int argc,char**argv){
 if(argc<3)return 1;FILE*f=fopen(argv[1],"r");long m,n;fscanf(f,"%ld%ld",&m,&n);
 fmpz_poly_mat_t A;fmpz_poly_mat_init(A,m,n);
 fmpz_t x;fmpz_init(x);
 for(long j=0;j<n;j++)for(long i=0;i<m;i++){
  long len;fscanf(f,"%ld",&len);for(long k=0;k<len;k++){fmpz_fread(f,x);fmpz_poly_set_coeff_fmpz(fmpz_poly_mat_entry(A,i,j),k,x);}
 }
 fclose(f);
 long*d=malloc(n*sizeof(long)),*pos=malloc(n*sizeof(long));fmpz*lc=malloc(n*sizeof(fmpz));int*alive=malloc(n*sizeof(int));long live=0;
 for(long j=0;j<n;j++){fmpz_init(lc+j);lead(A,j,d+j,pos+j,lc+j);alive[j]=d[j]>=0;live+=alive[j];}
 long steps=0;double st=(double)clock()/CLOCKS_PER_SEC;
 while(1){
  long a=-1,b=-1;
  // Prefer the least-degree reducer in the colliding leading position.
  for(long j=0;j<n&&a<0;j++)if(alive[j])for(long k=0;k<j;k++)if(alive[k]&&pos[k]==pos[j]){a=j;b=k;break;}
  if(a<0)break;
  if(d[a]<d[b]||(d[a]==d[b]&&fmpz_bits(lc+a)<fmpz_bits(lc+b))){long z=a;a=b;b=z;}
  subtract_shift(A,a,b,d[a]-d[b],lc+a,lc+b);
  lead(A,a,d+a,pos+a,lc+a);
  if(d[a]<0){alive[a]=0;live--;}
  if(++steps%100==0){fprintf(stderr,"weak steps %ld live %ld seconds %.1f bits %lu\n",steps,live,(double)clock()/CLOCKS_PER_SEC-st,fmpz_bits(lc+a));fflush(stderr);}
 }
 fprintf(stderr,"weak reduced rank %ld steps%ld\n",live,steps);fflush(stderr);
 // Reduce off-diagonal pivot rows, still over Q[t] via primitive integer columns.
 fmpz_t c;fmpz_init(c);
 long redsteps=0;
 while(1){
  long a=-1,b=-1,maxd=-1,maxpos=-1;
  for(long j=0;j<n;j++)if(alive[j])for(long k=0;k<n;k++)if(alive[k]&&j!=k){
   long e=fmpz_poly_degree(fmpz_poly_mat_entry(A,pos[k],j));
   if(e>=d[k]&&(e>maxd||(e==maxd&&pos[k]>maxpos))){a=j;b=k;maxd=e;maxpos=pos[k];}
  }
  if(a<0)break;
  fmpz_poly_get_coeff_fmpz(c,fmpz_poly_mat_entry(A,pos[b],a),maxd);
  long oldd=d[a],oldpos=pos[a];
  subtract_shift(A,a,b,maxd-d[b],c,lc+b);
  lead(A,a,d+a,pos+a,lc+a);
  if(oldd!=d[a]||oldpos!=pos[a]){fprintf(stderr,"pivot changed\n");return 3;}
  if(++redsteps%100==0){fprintf(stderr,"strong steps %ld seconds %.1f bits %lu\n",redsteps,(double)clock()/CLOCKS_PER_SEC-st,fmpz_bits(lc+a));fflush(stderr);}
 }
 long*inds=malloc(live*sizeof(long)),z=0;for(long j=0;j<n;j++)if(alive[j])inds[z++]=j;
 for(long j=0;j<live;j++){long k=j;for(long i=j+1;i<live;i++)if(pos[inds[i]]<pos[inds[k]])k=i;long tmp=inds[j];inds[j]=inds[k];inds[k]=tmp;}
 FILE*out=fopen(argv[2],"w");fprintf(out,"%ld %ld\n",m,live);
 // Print column integer numerator polynomials, with common signed pivot denominator.
 long sum=0,maxd=0,maxbits=0;
 for(long j=0;j<live;j++){
  long k=inds[j];sum+=d[k];if(d[k]>maxd)maxd=d[k];
  fprintf(out,"%ld %ld ",pos[k],d[k]);fmpz_fprint(out,lc+k);fputc('\n',out);
  for(long i=0;i<m;i++){fmpz_poly_t q;fmpz_poly_init(q);fmpz_poly_set(q,fmpz_poly_mat_entry(A,i,k));fmpz_poly_fprint(out,q);fputc('\n',out);fmpz_poly_clear(q);}
 }
 fclose(out);fprintf(stderr,"Popov rank %ld max degree %ld degree sum %ld redsteps %ld elapsed %.1fs\n",live,maxd,sum,redsteps,(double)clock()/CLOCKS_PER_SEC-st);return 0;
}

static void read_popov(fmpz_poly_mat_t A,const char *path){
 FILE*f=fopen(path,"r");long m,n;fscanf(f,"%ld%ld",&m,&n);fmpz_poly_mat_init(A,m,n);fmpz_t x;fmpz_init(x);
 for(long j=0;j<n;j++){long i0,d;fscanf(f,"%ld%ld",&i0,&d);fmpz_fread(f,x);
  for(long i=0;i<m;i++)fmpz_poly_fread(f,fmpz_poly_mat_entry(A,i,j));}
 fmpz_clear(x);fclose(f);
}
static int compose_basis(int argc,char**argv){
 if(argc!=5)return 1;
 fmpz_poly_mat_t Q,B,New;read_popov(Q,argv[2]);read_popov(B,argv[3]);long oldn=fmpz_poly_mat_nrows(Q),k=fmpz_poly_mat_ncols(Q),nk=fmpz_poly_mat_ncols(B);if(fmpz_poly_mat_nrows(B)!=5*k)return 2;
 FILE *f=fopen(argv[1],"r");
 long newn;
 if(!f || fscanf(f,"%ld",&newn)!=1)return 3;
 int *cj=malloc(newn*sizeof(int)),*ci=malloc(newn*sizeof(int));
 for(long i=0;i<newn;i++)if(fscanf(f,"%d%d",&cj[i],&ci[i])!=2)return 3;
 fclose(f);fmpz_poly_mat_init(New,newn,nk);
 fmpz_poly_t tmp;fmpz_poly_init(tmp);
 for(long i=0;i<newn;i++){
   for(long l=0;l<nk;l++){
     for(long a=0;a<k;a++){
       const fmpz_poly_struct *u=fmpz_poly_mat_entry(Q,ci[i],a);
       const fmpz_poly_struct *v=fmpz_poly_mat_entry(B,cj[i]*k+a,l);
       if(fmpz_poly_is_zero(u)||fmpz_poly_is_zero(v))continue;
       fmpz_poly_mul(tmp,u,v);
       fmpz_poly_add(fmpz_poly_mat_entry(New,i,l),fmpz_poly_mat_entry(New,i,l),tmp);
     }
   }
   if(i%100==0){fprintf(stderr,"row %ld/%ld\n",i,newn);fflush(stderr);}
 }
 fmpz_poly_clear(tmp);
 FILE*out=fopen(argv[4],"w");fprintf(out,"%ld %ld\n",newn,nk);
 for(long j=0;j<nk;j++){
  fmpz_t g,c;fmpz_init(g);fmpz_init(c);for(long i=0;i<newn;i++){fmpz_poly_content(c,fmpz_poly_mat_entry(New,i,j));fmpz_gcd(g,g,c);if(fmpz_is_one(g))break;}
  if(fmpz_is_zero(g))return 4;
  for(long i=0;i<newn;i++){if(!fmpz_is_one(g))fmpz_poly_scalar_divexact_fmpz(fmpz_poly_mat_entry(New,i,j),fmpz_poly_mat_entry(New,i,j),g);fmpz_poly_fprint(out,fmpz_poly_mat_entry(New,i,j));fputc('\n',out);}
  fmpz_clear(g);fmpz_clear(c);
 }
 fclose(out);return 0;
}

int main(int argc,char **argv){
 if(argc<2)return 1;
 if(!strcmp(argv[1],"reduce"))return reduce_basis(argc-1,argv+1);
 if(!strcmp(argv[1],"compose"))return compose_basis(argc-1,argv+1);
 return 1;
}
