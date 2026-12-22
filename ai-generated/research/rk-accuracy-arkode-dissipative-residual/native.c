#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <arkode/arkode.h>
#include <arkode/arkode_arkstep.h>
#include <arkode/arkode_ls.h>
#include <nvector/nvector_serial.h>
#include <sunlinsol/sunlinsol_spgmr.h>
#define N 64
#define MAXS 16
typedef struct {double adv,diff,stages[MAXS][N],ts[MAXS];int ns;} Problem;
static int matvec(N_Vector y,N_Vector out,Problem*p) {
  double *x=N_VGetArrayPointer(y),*f=N_VGetArrayPointer(out);
  for(int i=0;i<N;i++) {
    f[i]=-(2*p->diff+p->adv)*x[i]+(i? (p->diff+p->adv)*x[i-1]:0)+(i<N-1?p->diff*x[i+1]:0);
  }
  return 0;
}
static int rhs(sunrealtype t,N_Vector y,N_Vector out,void*data){return matvec(y,out,data);}
static int jt(N_Vector v,N_Vector Jv,sunrealtype t,N_Vector y,N_Vector fy,void*data,N_Vector tmp){return matvec(v,Jv,data);}
static int stage(sunrealtype t,N_Vector y,void*data){
  Problem*p=data;if(p->ns>=MAXS)return -1;p->ts[p->ns]=t;
  for(int j=0;j<N;j++)p->stages[p->ns][j]=NV_Ith_S(y,j);
  p->ns++;return 0;
}
static void vec(const double*x,int n){for(int i=0;i<n;i++)printf("%.17g%c",x[i],i+1==n?'\n':' ');}
#define CK(x) do{int rc=(x);if(rc<0){fprintf(stderr,"%s=%d\n",#x,rc);return 2;}}while(0)
int main(int argc,char**argv){
 if(argc!=8)return 1;
 int meth=atoi(argv[1]),ded=atoi(argv[2]),profile=atoi(argv[5]),maxl=atoi(argv[7]);
 double h=atof(argv[3]),adv=atof(argv[4]),tol=atof(argv[6]);
 Problem p={.adv=adv,.diff=1.0,.ns=0};SUNContext ctx;CK(SUNContext_Create(SUN_COMM_NULL,&ctx));
 N_Vector y=N_VNew_Serial(N,ctx);
 double y0[N];
 for(int j=0;j<N;j++){double x=(j+1.)/(N+1.);y0[j]=profile==0?sin(acos(-1.)*x):exp(-150*(x-.3)*(x-.3));NV_Ith_S(y,j)=y0[j];}
 void*m=ARKStepCreate(NULL,rhs,0.,y,ctx);if(!m)return 3;
 CK(ARKodeSetUserData(m,&p));
 CK(ARKStepSetTableNum(m,meth==0?ARKODE_SDIRK_2_1_2:ARKODE_CASH_5_2_4,ARKODE_ERK_NONE));
 CK(ARKodeSStolerances(m,tol,tol*.01));
 CK(ARKodeSetFixedStep(m,h));
 CK(ARKodeSetLinear(m,0));
 CK(ARKodeSetDeduceImplicitRhs(m,ded));
 CK(ARKodeSetPostprocessStageFn(m,stage));
 SUNLinearSolver ls=SUNLinSol_SPGMR(y,SUN_PREC_NONE,maxl,ctx);if(!ls)return 4;
 CK(SUNLinSol_SPGMRSetMaxRestarts(ls,5));
 CK(ARKodeSetLinearSolver(m,ls,NULL));
 CK(ARKodeSetJacTimes(m,NULL,jt));
 ARKodeButcherTable bi=NULL,be=NULL;
 CK(ARKStepGetCurrentButcherTables(m,&bi,&be));if(!bi)return 5;
 sunrealtype t,hl;int flag=ARKodeEvolve(m,h,y,&t,ARK_ONE_STEP);
 long nstep,nrhs,nlin;CK(ARKodeGetNumSteps(m,&nstep));CK(ARKodeGetNumRhsEvals(m,1,&nrhs));CK(ARKodeGetNumLinIters(m,&nlin));CK(ARKodeGetLastStep(m,&hl));
 if(flag<0||nstep!=1||p.ns!=bi->stages){fprintf(stderr,"flag=%d nstep=%ld stages=%d expected=%d\n",flag,nstep,p.ns,bi->stages);return 6;}
 printf("%d %ld %ld %.17g %.17g\n",p.ns,nrhs,nlin,t,hl);
 for(int i=0;i<p.ns;i++)vec(bi->A[i],p.ns);
 vec(bi->b,p.ns);vec(bi->c,p.ns);vec(p.ts,p.ns);vec(y0,N);vec(N_VGetArrayPointer(y),N);
 for(int i=0;i<p.ns;i++)vec(p.stages[i],N);
 ARKodeFree(&m);SUNLinSolFree(ls);N_VDestroy(y);SUNContext_Free(&ctx);
 return 0;
}
