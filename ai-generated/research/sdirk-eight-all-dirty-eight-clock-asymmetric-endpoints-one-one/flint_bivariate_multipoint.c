/* Exact finite-field grid residue for eliminating U, preserving nominal degrees. */
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long ul;
typedef long sl;
typedef struct {ul n,ninv,norm;} mod_t;
typedef struct {ul *coeffs;sl alloc,length;mod_t mod;} P;
extern void nmod_poly_init(P*,ul);
extern void nmod_poly_clear(P*);
extern void nmod_poly_interpolate_nmod_vec_fast(P*,const ul*,const ul*,sl);
extern int rk_mp(ul*,const ul*,sl,sl,const ul*,sl,sl,ul,sl);
static ul peval(const ul *a,sl lim,ul h,ul p){
    ul y=0;
    while(lim--)y=((__uint128_t)y*h+a[lim])%p;
    return y;
}
static int survives(const ul *a,sl h,sl d,sl u,ul h0,ul p){
    a+=h*d*u;
    for(sl j=0;j<d;j++) if(peval(a+h*j,h,h0,p)) return 1;
    return 0;
}
int rk_mp2(ul *out,const ul *a,sl ha,sl da,sl ua,const ul *b,sl hb,sl db,sl ub,ul p,sl wh,sl wd){
    if(wh<1 || wd<1 || (ul)wh>=p || (ul)wd>=p) return 1;
    ul *pts=malloc((size_t)wh*sizeof(ul));
    ul *block=malloc((size_t)(wh*wd+da*(ua+1)+db*(ub+1)+wd)*sizeof(ul));
    if(!pts||!block){free(pts);free(block);return 2;}
    ul *arr=block,*A=arr+wh*wd,*B=A+da*(ua+1),*tmp=B+db*(ub+1);
    sl n=0;
    for(ul h=0;n<wh && h<p;h++)
        if(survives(a,ha,da,ua,h,p)&&survives(b,hb,db,ub,h,p))pts[n++]=h;
    if(n!=wh){free(pts);free(block);return 3;}
    for(sl i=0;i<wh;i++){
        for(sl j=0;j<da*(ua+1);j++)A[j]=peval(a+ha*j,ha,pts[i],p);
        for(sl j=0;j<db*(ub+1);j++)B[j]=peval(b+hb*j,hb,pts[i],p);
        if(rk_mp(tmp,A,da,ua,B,db,ub,p,wd)){free(pts);free(block);return 4;}
        for(sl j=0;j<wd;j++)arr[j*wh+i]=tmp[j];
    }
    P F;nmod_poly_init(&F,p);
    memset(out,0,(size_t)wh*wd*sizeof(ul));
    for(sl j=0;j<wd;j++){
        nmod_poly_interpolate_nmod_vec_fast(&F,pts,arr+j*wh,wh);
        if(F.length>wh){nmod_poly_clear(&F);free(pts);free(block);return 5;}
        if(F.length)memcpy(out+j*wh,F.coeffs,F.length*sizeof(ul));
    }
    nmod_poly_clear(&F);free(pts);free(block);
    return 0;
}
