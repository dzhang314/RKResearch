#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <arkode/arkode.h>
#include <arkode/arkode_arkstep.h>
#include <arkode/arkode_ls.h>
#include <nvector/nvector_serial.h>
#include <sunlinsol/sunlinsol_spgmr.h>
#define N 24
#define MAXS 16
typedef struct { double adv,diff,cubic,stages[MAXS][N],ts[MAXS];long ns;} Problem;
static void coeff(double t,Problem*p,double*d,double*a,double*k){*d=p->diff*(1+.5*sin(13*t));*a=p->adv*(1+.4*cos(7*t));*k=p->cubic*(1+.25*cos(11*t));}
static int rhs(sunrealtype t,N_Vector y,N_Vector out,void*data){
 Problem*p=data;double d,a,k;coeff(t,p,&d,&a,&k);double*x=N_VGetArrayPointer(y),*f=N_VGetArrayPointer(out);
 for(int i=0;i<N;i++) f[i]=-(2*d+a)*x[i]+(i?(d+a)*x[i-1]:0)+(i<N-1?d*x[i+1]:0)-k*x[i]*x[i]*x[i];
 return 0;
}
static int jt(N_Vector v,N_Vector Jv,sunrealtype t,N_Vector y,N_Vector fy,void*data,N_Vector tmp){
 Problem*p=data;double d,a,k;coeff(t,p,&d,&a,&k);double*x=N_VGetArrayPointer(v),*f=N_VGetArrayPointer(Jv),*Y=N_VGetArrayPointer(y);
 for(int i=0;i<N;i++)f[i]=-(2*d+a+3*k*Y[i]*Y[i])*x[i]+(i?(d+a)*x[i-1]:0)+(i<N-1?d*x[i+1]:0);
 return 0;
}
static int prec(sunrealtype t,N_Vector y,N_Vector fy,N_Vector r,N_Vector z,sunrealtype gamma,sunrealtype delta,int lr,void*data){
 Problem*p=data;double d,a,k;coeff(t,p,&d,&a,&k);
 for(int i=0;i<N;i++)NV_Ith_S(z,i)=NV_Ith_S(r,i)/(1+gamma*(2*d+a+3*k*NV_Ith_S(y,i)*NV_Ith_S(y,i)));
 return 0;
}
static int stage(sunrealtype t,N_Vector y,void*data){Problem*p=data;int i=p->ns%MAXS;p->ts[i]=t;for(int j=0;j<N;j++)p->stages[i][j]=NV_Ith_S(y,j);p->ns++;return 0;}
static void vec(const double*x,int n){for(int i=0;i<n;i++)printf("%.17g%c",x[i],i+1==n?'\n':' ');}
#define CK(x) do{int rc=(x);if(rc<0){fprintf(stderr,"%s=%d\n",#x,rc);return 2;}}while(0)
int main(int argc,char**argv){
 if(argc!=9)return 1;
 int meth=atoi(argv[1]),ded=atoi(argv[2]),profile=atoi(argv[5]),pc=atoi(argv[7]);double tol=atof(argv[6]),ncoef=atof(argv[8]);
 Problem p={.adv=atof(argv[3]),.diff=4.0,.cubic=atof(argv[4]),.ns=0};SUNContext ctx;CK(SUNContext_Create(SUN_COMM_NULL,&ctx));
 N_Vector y=N_VNew_Serial(N,ctx);double y0[N];
 for(int j=0;j<N;j++){double x=(j+1.)/(N+1.);y0[j]=profile==0?sin(acos(-1.)*x):exp(-150*(x-.3)*(x-.3));NV_Ith_S(y,j)=y0[j];}
 void*m=ARKStepCreate(NULL,rhs,0.,y,ctx);if(!m)return 3;
 CK(ARKodeSetUserData(m,&p));CK(ARKStepSetTableNum(m,meth==0?ARKODE_SDIRK_2_1_2:meth==1?ARKODE_CASH_5_2_4:ARKODE_SDIRK_5_3_4,ARKODE_ERK_NONE));
 CK(ARKodeSStolerances(m,tol,tol*.01));CK(ARKodeSetInitStep(m,.1));CK(ARKodeSetStopTime(m,.5));CK(ARKodeSetNonlinear(m));CK(ARKodeSetMaxNonlinIters(m,8));CK(ARKodeSetNonlinConvCoef(m,ncoef));CK(ARKodeSetDeduceImplicitRhs(m,ded));CK(ARKodeSetPostprocessStageFn(m,stage));
 SUNLinearSolver ls=SUNLinSol_SPGMR(y,pc?SUN_PREC_LEFT:SUN_PREC_NONE,12,ctx);if(!ls)return 4;
 CK(SUNLinSol_SPGMRSetMaxRestarts(ls,5));CK(ARKodeSetLinearSolver(m,ls,NULL));CK(ARKodeSetJacTimes(m,NULL,jt));if(pc)CK(ARKodeSetPreconditioner(m,NULL,prec));
 ARKodeButcherTable bi=NULL,be=NULL;CK(ARKStepGetCurrentButcherTables(m,&bi,&be));if(!bi)return 5;int s=bi->stages;
 printf("%d %d\n",s,N);for(int i=0;i<s;i++)vec(bi->A[i],s);vec(bi->b,s);vec(bi->c,s);
#ifdef ESTIMATOR_TRACE
  vec(bi->d,s);N_Vector est=N_VClone(y),ew=N_VClone(y);
#endif
  vec(y0,N);
 double t=0,hl;long nstep,nrhs,nlin,ntry,nfail,nnon;int flag;
 for(int q=0;q<10000 && t<.5-1e-14;q++){
  long prev=p.ns;
  flag=ARKodeEvolve(m,.5,y,&t,ARK_ONE_STEP);
  if(flag<0||p.ns-prev<s){fprintf(stderr,"flag=%d callbacks=%ld stages=%d\n",flag,p.ns-prev,s);return 6;}
  CK(ARKodeGetLastStep(m,&hl));CK(ARKodeGetNumSteps(m,&nstep));CK(ARKodeGetNumRhsEvals(m,1,&nrhs));CK(ARKodeGetNumLinIters(m,&nlin));CK(ARKodeGetNumStepAttempts(m,&ntry));CK(ARKodeGetNumErrTestFails(m,&nfail));CK(ARKodeGetNumNonlinSolvConvFails(m,&nnon));
  printf("STEP %.17g %.17g %ld %ld %ld %ld %ld %ld\n",t,hl,nstep,nrhs,nlin,ntry,nfail,nnon);
  vec(N_VGetArrayPointer(y),N);
#ifdef ESTIMATOR_TRACE
  CK(ARKodeGetEstLocalErrors(m,est));CK(ARKodeGetErrWeights(m,ew));vec(N_VGetArrayPointer(est),N);vec(N_VGetArrayPointer(ew),N);
#endif
  for(int i=0;i<s;i++){int k=(p.ns-s+i)%MAXS;printf("%.17g ",p.ts[k]);vec(p.stages[k],N);}
 }
 if(t<.5-1e-14)return 7;
 #ifdef ESTIMATOR_TRACE
 N_VDestroy(est);N_VDestroy(ew);
#endif
 ARKodeFree(&m);SUNLinSolFree(ls);N_VDestroy(y);SUNContext_Free(&ctx);return 0;
}
