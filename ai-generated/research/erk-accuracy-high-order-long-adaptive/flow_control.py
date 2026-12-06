"""Exact affine shared-R controller and analytic local true-flow controls."""
import math
from gmpy2 import mpq as Q
import gmpy2 as G
from flint import arb,fmpq,ctx
from controller import next_ticks,sq
import design as d

def cv(x):
 a=Q(x);return arb(fmpq(int(a.numerator),int(a.denominator)))
def bounds(x):return tuple(Q(str(v.fmpq()))for v in (x.lower(),x.upper()))
def norm_interval(e,d):
 lo=hi=Q(0)
 for v in e[:d]:
  a,b=bounds(v);lo+=(Q(0)if a<=0<=b else min(abs(a),abs(b)))**2;hi+=max(abs(a),abs(b))**2
 with G.context(precision=128,round=G.RoundDown):a=Q(G.sqrt(G.mpfr(lo/d)))
 with G.context(precision=128,round=G.RoundUp):b=Q(G.sqrt(G.mpfr(hi/d)))
 return a,b

def flow(mid,y,h,bits=256):
 ctx.prec=bits;T=cv(h)
 if mid=='noncommuting-linear-time':
  x,z,t=map(cv,y);w=z*(2*T).exp()
  return ((x-t*z)*(-T).exp()+(t+T)*w,w,t+T)
 assert mid=='ou-second-moment'
 x,y,a,b,z=map(cv,y);omega=arb(15).sqrt()/4
 S=(omega*T).sin()/omega;C=(omega*T).cos();D=(-T/4).exp()
 u=D*(C+S/4);v=D*S;w=-v;t=D*(C-S/4)
 # C'=LC+CL^T+diag(0,1), stationary covariance I.
 a-=1;z-=1
 return (u*x+v*y,w*x+t*y,1+u*u*a+2*u*v*b+v*v*z,
         u*w*a+(u*t+v*w)*b+v*t*z,1+w*w*a+2*w*t*b+t*t*z)
def local_error(mid,y,h,Y,d0):
 t=flow(mid,tuple(map(Q,y)),Q(h));return norm_interval(tuple(cv(Q(x))-v for x,v in zip(Y,t)),d0)

def Mv(y):
 x,y,a,b,z,k=y
 return (y,-x-y/2,2*b,z-a-b/2,-2*b-z+k,Q(0))
def affine_poly(coef,y,h):
 # Exact R(hM) action on augmented rational state (y,1).
 v=tuple((*y,Q(1)));w=tuple(coef[0]*a for a in v)
 for c in coef[1:]:
  v=tuple(h*x for x in Mv(v));w=tuple(a+c*b for a,b in zip(w,v))
 assert w[-1]==1
 return w[:-1]
def exact_R(r):
 if any(Q(a)!=Q(b)for a,b in r):raise ValueError('not exact rational R')
 v=[Q(a)for a,b in r]
 while len(v)>1 and v[-1]==0:v.pop()
 return tuple(v)

def run_exact_equal_R(S,m,ref):
 assert m['id']=='ou-second-moment'
 y0=tuple(map(Q,m['initialState']));T=Q(m['horizon']);unit=T/d.TICKS
 pairs=(('Dormand-Prince 65 (6)','Verner 65 (6)'),('ERK11-signed25','ERK11-weighted23'))
 truth=tuple(map(Q,ref['endpoint']));rad=Q(ref['radiusUpper'])
 Z=[]
 for K in pairs:
  a,b=K;coef=exact_R(S[a]['linearProfile']);assert coef==exact_R(S[b]['linearProfile'])
  p=S[a]['order'];assert p==S[b]['order']
  for ex in sorted({v for x in d.TOLS.values()for v in x}):
   tol2=Q(2)**(-2*ex);i=0;h=d.INITIAL_TICKS;y=y0;grid=[];rejects=0;attempts=0
   costs={k:0 for k in K};reuse=False
   while i<d.TICKS:
    h=min(h,d.TICKS-i)
    # Shared exact controller, stop only when both methods would exceed
    # the maximum trial budget. Exact cost for each distinct stage count.
    new={k:3*S[k]['usedStages']-1-int(reuse)for k in K}
    if min(costs[k]+new[k]for k in K)>d.MAX_RHS:break
    H=unit*h;U=affine_poly(coef,y,H);V=affine_poly(coef,affine_poly(coef,y,H/2),H/2)
    e2=sq(tuple(x-z for x,z in zip(V,U)),len(y))/(2**p-1)**2
    attempts+=1
    for k in K:costs[k]+=new[k]
    h1=next_ticks(h,e2,tol2,p)
    if e2<=tol2:
     i+=h;grid.append(h);y=V;reuse=False
    else:
     rejects+=1;reuse=True
     if h==1:break
     h1=min(h-1,h1)
    h=h1
   out={'methods':list(K),'order':p,'toleranceExponent':ex,'complete':i==d.TICKS,'acceptedTicks':grid,
        'attempts':attempts,'rejects':rejects,'costs':costs,'budgetFeasible':{k:costs[k]<=d.MAX_RHS for k in K}}
   if i==d.TICKS:
    s2=sq(tuple(a-b for a,b in zip(y,truth)),len(y))
    with G.context(precision=256):e=float(G.sqrt(G.mpfr(s2)))
    out['endpointErrorCenterRMS']=e;out['truthRadius']=float(rad)
   Z.append(out)
 return Z
