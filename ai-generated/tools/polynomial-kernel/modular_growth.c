/* Bounded-degree polynomial overlap kernel over a prime field.
 * Input: old column basis and a slice plan, with one representative
 * and all overlaps per new monomial. Output: column Popov basis.
 */
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <flint/flint.h>
#include <flint/ulong_extras.h>
#include <flint/nmod_mat.h>
#include <flint/nmod_poly.h>
#include <flint/nmod_poly_mat.h>
static ulong p;
static slong maxdeg(nmod_poly_mat_t A){
 slong d=-1;for(slong i=0;i<nmod_poly_mat_nrows(A);i++)for(slong j=0;j<nmod_poly_mat_ncols(A);j++)if(nmod_poly_degree(nmod_poly_mat_entry(A,i,j))>d)d=nmod_poly_degree(nmod_poly_mat_entry(A,i,j));return d;
}
static void lead(nmod_poly_mat_t A,slong j,slong *d,slong *pos,ulong *c){
 *d=-1;*pos=-1;*c=0;
 for(slong i=0;i<nmod_poly_mat_nrows(A);i++){slong e=nmod_poly_degree(nmod_poly_mat_entry(A,i,j));if(e>=*d&&e>=0){*d=e;*pos=i;*c=nmod_poly_get_coeff_ui(nmod_poly_mat_entry(A,i,j),e);}}
}
static void subtract_shift(nmod_poly_mat_t A,slong j,slong k,slong shift,ulong coeff){
 nmod_poly_t tmp;nmod_poly_init(tmp,p);
 for(slong i=0;i<nmod_poly_mat_nrows(A);i++){
  nmod_poly_shift_left(tmp,nmod_poly_mat_entry(A,i,k),shift);
  nmod_poly_scalar_mul_nmod(tmp,tmp,coeff);
  nmod_poly_sub(nmod_poly_mat_entry(A,i,j),nmod_poly_mat_entry(A,i,j),tmp);
 }
 nmod_poly_clear(tmp);
}
static void popov(nmod_poly_mat_t A){
 slong m=nmod_poly_mat_nrows(A),n=nmod_poly_mat_ncols(A);
 slong*d=malloc(n*sizeof(slong)),*pos=malloc(n*sizeof(slong));ulong*c=malloc(n*sizeof(ulong));long steps=0;
 for(slong j=0;j<n;j++)lead(A,j,d+j,pos+j,c+j);
 while(1){
  slong a=-1,b=-1;for(slong j=0;j<n&&a<0;j++)for(slong k=0;k<j;k++)if(pos[k]==pos[j]){a=j;b=k;break;}
  if(a<0)break;
  if(d[a]<d[b]){slong tmp=a;a=b;b=tmp;}
  subtract_shift(A,a,b,d[a]-d[b],(c[a]*n_invmod(c[b],p))%p);
  lead(A,a,d+a,pos+a,c+a);if(d[a]<0){fprintf(stderr,"popov zero column\n");exit(8);}steps++;
 }
 for(slong j=0;j<n;j++){ulong inv=n_invmod(c[j],p);for(slong i=0;i<m;i++)nmod_poly_scalar_mul_nmod(nmod_poly_mat_entry(A,i,j),nmod_poly_mat_entry(A,i,j),inv);c[j]=1;}
 while(1){
  slong a=-1,b=-1,maxd=-1,maxpos=-1;
  for(slong j=0;j<n;j++)for(slong k=0;k<n;k++)if(j!=k){
   slong e=nmod_poly_degree(nmod_poly_mat_entry(A,pos[k],j));
   if(e>=d[k]&&(e>maxd||(e==maxd&&pos[k]>maxpos))){a=j;b=k;maxd=e;maxpos=pos[k];}
  }
  if(a<0)break;
  subtract_shift(A,a,b,maxd-d[b],nmod_poly_get_coeff_ui(nmod_poly_mat_entry(A,pos[b],a),maxd));
  slong dd,pp;ulong cc;lead(A,a,&dd,&pp,&cc);
  if(dd!=d[a]||pp!=pos[a]||cc!=1){fprintf(stderr,"popov pivot changed %ld %ld from %ld %ld\n",dd,pp,d[a],pos[a]);exit(9);}steps++;
 }
 for(slong j=0;j<n;j++){
  slong k=j;for(slong i=j+1;i<n;i++)if(pos[i]<pos[k])k=i;
  if(k!=j){slong tmp=pos[k];pos[k]=pos[j];pos[j]=tmp;tmp=d[k];d[k]=d[j];d[j]=tmp;
   for(slong i=0;i<m;i++)nmod_poly_swap(nmod_poly_mat_entry(A,i,j),nmod_poly_mat_entry(A,i,k));}
 }
 fprintf(stderr,"Popov steps %ld max degree %ld pivot degree sum ",steps,maxdeg(A));slong sum=0;for(slong j=0;j<n;j++)sum+=d[j];fprintf(stderr,"%ld\n",sum);fflush(stderr);
 free(d);free(pos);free(c);
}
int main(int argc,char**argv){
 if(argc!=7)return 1;
 p=strtoul(argv[1],NULL,10);
 int D=atoi(argv[2]);long target=atol(argv[3]);
 FILE *f=fopen(argv[4],"r");
 if(!f)return 2;
 long oldn,k;
 if(fscanf(f,"%ld%ld",&oldn,&k)!=2)return 2;
 nmod_poly_mat_t Q;nmod_poly_mat_init(Q,oldn,k,p);
 for(long i=0;i<oldn;i++)for(long j=0;j<k;j++)nmod_poly_fread(f,nmod_poly_mat_entry(Q,i,j));
 fclose(f);long degree=maxdeg(Q);
 f=fopen(argv[5],"r");long newn,nr=0;
 if(!f||fscanf(f,"%ld",&newn)!=1)return 2;
 int *cj=malloc(newn*sizeof(int)),*ci=malloc(newn*sizeof(int));
 int *j1=malloc(4*newn*sizeof(int)),*i1=malloc(4*newn*sizeof(int));
 int *j0=malloc(4*newn*sizeof(int)),*i0=malloc(4*newn*sizeof(int));
 for(long i=0;i<newn;i++){
   int ct,j,iold;fscanf(f,"%d%d%d",&ct,&j,&iold);cj[i]=j;ci[i]=iold;
   for(int u=1;u<ct;u++){int j2,i2;fscanf(f,"%d%d",&j2,&i2);j1[nr]=j2;i1[nr]=i2;j0[nr]=j;i0[nr]=iold;nr++;}
 }
 fclose(f);long rank=5*k-target,nn=5*k,nsamp=D+degree+1;
 fprintf(stderr,"sample kernel D%d Qdegree%ld samples%ld unknown%ld, overlap%ld\n",D,degree,nsamp,nn*(D+1),nr);fflush(stderr);
 nmod_mat_t M;nmod_mat_init(M,nsamp*rank,nn*(D+1),p);
 long got=0;
 for(ulong c=2;got<nsamp&&c<p;c++){
  nmod_mat_t qn,R;nmod_mat_init(qn,oldn,k,p);nmod_poly_mat_evaluate_nmod(qn,Q,c);nmod_mat_init(R,nr,nn,p);
  for(long i=0;i<nr;i++)for(long j=0;j<k;j++){ulong v=nmod_mat_entry(qn,i0[i],j);nmod_mat_entry(R,i,j1[i]*k+j)=nmod_mat_entry(qn,i1[i],j);nmod_mat_entry(R,i,j0[i]*k+j)=v?p-v:0;}
  nmod_mat_clear(qn);long rr=nmod_mat_rref(R);
  if(rr!=rank){nmod_mat_clear(R);continue;}
  ulong cc=1;
  for(int d=0;d<=D;d++){for(long i=0;i<rank;i++)for(long j=0;j<nn;j++)nmod_mat_entry(M,got*rank+i,d*nn+j)=nmod_mat_entry(R,i,j)*cc%p;cc=cc*c%p;}
  nmod_mat_clear(R);got++;
  if(got%5==0){fprintf(stderr,"samples %ld/%ld\n",got,nsamp);fflush(stderr);}
 }
 if(got!=nsamp)return 3;
 nmod_mat_t N;nmod_mat_init(N,nn*(D+1),nn*(D+1),p);
 double st=(double)clock()/CLOCKS_PER_SEC;slong null=nmod_mat_nullspace(N,M);nmod_mat_clear(M);
 fprintf(stderr,"coefficient nullity %ld elapsed %.1fs\n",null,(double)clock()/CLOCKS_PER_SEC-st);fflush(stderr);
 nmod_poly_mat_t B;nmod_poly_mat_init(B,nn,null,p);
 for(long j=0;j<null;j++)for(long i=0;i<nn;i++)for(int d=0;d<=D;d++)nmod_poly_set_coeff_ui(nmod_poly_mat_entry(B,i,j),d,nmod_mat_entry(N,d*nn+i,j));
 nmod_mat_clear(N);
 // Polynomial generating set has redundant columns. Reduce and remove zeros.
 // weak leading position elimination.
 long *ds=malloc(null*sizeof(long)),*ps=malloc(null*sizeof(long));ulong*cs=malloc(null*sizeof(ulong));int*alive=malloc(null*sizeof(int));long live=0,red=0;
 for(long j=0;j<null;j++){lead(B,j,ds+j,ps+j,cs+j);alive[j]=ds[j]>=0;live+=alive[j];}
 while(1){
  long a=-1,b=-1;
  for(long j=0;j<null&&a<0;j++)if(alive[j])for(long k=0;k<j;k++)if(alive[k]&&ps[k]==ps[j]){a=j;b=k;break;}
  if(a<0)break;if(ds[a]<ds[b]){long z=a;a=b;b=z;}
  subtract_shift(B,a,b,ds[a]-ds[b],(cs[a]*n_invmod(cs[b],p))%p);
  lead(B,a,ds+a,ps+a,cs+a);
  if(ds[a]<0){alive[a]=0;live--;}
  red++;
 }
 fprintf(stderr,"weak rank%ld reductions%ld\n",live,red);fflush(stderr);
 if(live!=target)return 4;
 nmod_poly_mat_t K;nmod_poly_mat_init(K,nn,live,p);
 long idx=0;for(long j=0;j<null;j++)if(alive[j]){for(long i=0;i<nn;i++)nmod_poly_set(nmod_poly_mat_entry(K,i,idx),nmod_poly_mat_entry(B,i,j));idx++;}
 nmod_poly_mat_clear(B);popov(K);
 nmod_poly_mat_t New;nmod_poly_mat_init(New,newn,live,p);
 for(int j=0;j<5;j++){
  nmod_poly_mat_t Block,Prod;nmod_poly_mat_init(Block,k,live,p);nmod_poly_mat_init(Prod,oldn,live,p);
  for(long i=0;i<k;i++)for(long l=0;l<live;l++)nmod_poly_set(nmod_poly_mat_entry(Block,i,l),nmod_poly_mat_entry(K,j*k+i,l));
  nmod_poly_mat_mul(Prod,Q,Block);
  for(long i=0;i<newn;i++)if(cj[i]==j)for(long l=0;l<live;l++)nmod_poly_set(nmod_poly_mat_entry(New,i,l),nmod_poly_mat_entry(Prod,ci[i],l));
  nmod_poly_mat_clear(Block);nmod_poly_mat_clear(Prod);
 }
 nmod_poly_mat_clear(Q);nmod_poly_mat_clear(K);popov(New);
 FILE*out=fopen(argv[6],"w");fprintf(out,"%ld %ld\n",newn,live);
 for(long i=0;i<newn;i++)for(long j=0;j<live;j++){nmod_poly_fprint(out,nmod_poly_mat_entry(New,i,j));fputc('\n',out);}fclose(out);
 return 0;
}
