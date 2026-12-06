#!/usr/bin/env python3
"""Benign classical unforced Hodgkin–Huxley smooth gate model and exprel jets.

Original 1952 voltage sign convention. This is a numerical ODE/RHS-arithmetic
test, not a stimulation, biological design, or parameter-fitting workflow.
"""
import math
import sympy as S
import analytic_program as AP
from analytic_program import Q,G,ctx,arb,arb_series,cv,ep,fc,ub
KEY='hodgkin-huxley-removable-rate'
def constval(x):return x[0]if isinstance(x,arb_series)else x

def reciprocal_exprel_ball(x):
    """Validate x/(exp(x)-1), analytically extended at x=0.

    H_j(x0)=[z^j] integral_0^1 exp(s(x0+z)) ds
      = sum_{m>=0} x0^m/[j! m! (m+j+1)].
    Shared positive tail bound for all j. Compose with nilpotent part.
    """
    x0=constval(x);assert x0.is_finite()
    if x0>cv(Q(1,8))or x0<cv(Q(-1,8)):
        return x/(x.exp()-1)
    r=ub(x0);tol=Q(2)**(-ctx.prec-16);m=0;a=Q(1)
    while True:
        term=a*r/(m+1)
        if r<m+2:
            tail=term/(m+2)/(1-r/Q(m+2))
            if tail<=tol:break
        m+=1;a=term
        if m>1024:raise ArithmeticError('exprel tail bound size')
    v=[arb(1)]
    for i in range(1,m+1):v.append(v[-1]*x0/i)
    err=cv(-tail).union(cv(tail));n=x.prec-1 if isinstance(x,arb_series)else 0
    C=[sum((u/(math.factorial(j)*(k+j+1))for k,u in enumerate(v)),arb(0))+err for j in range(n+1)]
    if not C[0]>0:raise ArithmeticError('positive exprel-integral branch not certified')
    if not isinstance(x,arb_series):return 1/C[0]
    z=arb_series([arb(0)]+[x[i]for i in range(1,n+1)],prec=n+1)
    v=arb_series([C[-1]],prec=n+1)
    for u in reversed(C[:-1]):v=v*z+u
    return v.inv()

def reciprocal_exprel(x,mode='stable'):
    if isinstance(x,(arb,arb_series)):return reciprocal_exprel_ball(x)
    if isinstance(x,G.mpfr):
        if x==0:
            if mode=='unguarded':raise ArithmeticError('literal removable 0/0')
            return G.mpfr(1)
        d=G.expm1(x)if mode=='stable' else G.exp(x)-1
        if d==0:raise ArithmeticError('rounded exp(x)-1=0')
        return x/d
    if isinstance(x,S.Basic):return x/(S.exp(x)-1)
    if x==0:return 1.
    return x/math.expm1(x)
def voltage(y,R):
    V,n,m,h=y
    return -36*n*n*n*n*(V-12)-120*m*m*m*h*(V+115)-R(3,10)*(V+R(10613,1000))
def field(key,t,y,o,mode='stable'):
    assert key==KEY;R=o.R;E=o.exp;V,n,m,h=y
    an=R(1,10)*reciprocal_exprel((V+10)/10,mode);bn=R(1,8)*E(V/80)
    am=reciprocal_exprel((V+25)/10,mode);bm=4*E(V/18)
    ah=R(7,100)*E(V/20);bh=1/(1+E((V+30)/10))
    return voltage(y,R),an*(1-n)-bn*n,am*(1-m)-bm*m,ah*(1-h)-bh*h

def model():
    d=dict(id=KEY,dimension=4,variables=['V','n','m','h'],domain='computational neuroscience',broad_domain='computational neuroscience',
        subtype='multigate voltage-dependent conductance with removable singularities',duplicate_group=KEY,
        source=['https://doi.org/10.1113/jphysiol.1952.sp004764','https://www.damtp.cam.ac.uk/user/gold/pdfs/teaching/old_literature/HodgkinHuxley.pdf'],
        why='Classical 1952 membrane ODE with original voltage sign convention, rate laws (12),(13),(20)–(25), voltage balance (26), Table 3 coefficients, zero applied current. Three evolving gate fractions; distinct from two-state phenomenological excitability models. Numerical evaluation near two removable rate singularities; no stimulus design or biological optimization.',
        regimes=['exact m-rate removable point','one q11 ulp from m-rate point','one q11 ulp from n-rate point','exact n-rate removable point','background away from either'],
        states=[['-25','3/8','1/4','1/2'],['-1599/64','1/4','1/8','5/8'],['-1281/128','3/8','1/8','1/2'],['-10','5/16','1/8','5/8'],['0','5/16','1/16','5/8']],
        h='1/256',guards=[dict(label=f'gate {i} lower',const='0',terms=[[i,'1']])for i in range(1,4)]+[dict(label=f'gate {i} upper',const='1',terms=[[i,'-1']])for i in range(1,4)],
        tags=['autonomous','affine-exponential-rational','removable-singularity','mixed-state-scale','multigate'],aux=[])
    y=S.symbols(d['variables']);t=S.Symbol('t');d['equations']=list(map(str,field(KEY,t,y,AP.Ops(S.Rational,S.exp,S.sqrt,S.sin,S.log))))
    d['continuousExtension']='x/(exp(x)-1)=1 at x=0; analytic positive reciprocal of integral_0^1 exp(sx) ds.'
    return d

def calibration():
    ctx.prec=448;N=48;ctx.cap=N+1
    z=arb_series([arb(0),arb(1)],prec=N+1);g=reciprocal_exprel_ball(z)
    # Exact inverse convolution of 1/(j+1)! at zero.
    a=[Q(1)]
    for n in range(1,N+1):a.append(-sum(a[n-j]/math.factorial(j+1)for j in range(1,n+1)))
    assert all(ep(g[j].lower())<=v<=ep(g[j].upper())for j,v in enumerate(a))
    # Independent nonzero-center direct exponential quotient and enclosure.
    # Low-degree derivative jets on interval B, compared with exact points.
    degree=12;ctx.cap=degree+1;B=cv(Q(-1,32)).union(cv(Q(1,32)))
    Z=reciprocal_exprel_ball(arb_series([B,arb(1)],prec=degree+1));checks=0
    for x in (Q(-1,64),Q(0),Q(1,64)):
        if not x:u=[cv(v)for v in a[:degree+1]]
        else:
            z=arb_series([cv(x),arb(1)],prec=degree+1);w=z/(z.exp()-1);u=[w[j]for j in range(degree+1)]
        assert all((Z[j]-u[j]).contains(0)for j in range(degree+1));checks+=degree+1
    pointChecks=0
    for x in (Q(-3,2),Q(-1,8),Q(-1,1024),Q(0),Q(1,1024),Q(1,8),Q(3,2)):
        z=reciprocal_exprel_ball(cv(x));w=cv(x)/(cv(x).exp()-1)if x else arb(1)
        assert (z-w).contains(0);pointChecks+=1
    return dict(exactTaylorAtZero=N+1,intervalDerivativeChecks=checks,pointChecks=pointChecks)

class Program(AP.Program):
    def __init__(self,m,mode='stable'):
        super().__init__(m);self.mode=mode
    def evaluator(self,cast):
        if cast is G.mpfr:return lambda t,y:field(self.key,t,y,AP.os_mpfr(),self.mode)
        return self.ball
    def ball(self,t,y):return field(self.key,t,y,AP.os_arb())
    def oracle(self,q,t,y):
        y=tuple(map(Q,y));t=Q(t);prev=ctx.prec
        try:
            for bits in (max(128,q+80),256,512,1024,2048):
                if bits<q+20:continue
                ctx.prec=bits;v=self.ball(cv(t),tuple(map(cv,y)))
                with G.context(precision=q):
                    out=[G.mpfr(voltage(y,Q))]
                    for w in v[1:]:
                        if not w.is_finite():raise ArithmeticError('nonfinite oracle gate')
                        a,b=G.mpfr(ep(w.lower())),G.mpfr(ep(w.upper()))
                        if a!=b:break
                        out.append(a)
                if len(out)==4:return tuple(out)
            raise ArithmeticError('oracle gate rounding unresolved')
        finally:ctx.prec=prev
