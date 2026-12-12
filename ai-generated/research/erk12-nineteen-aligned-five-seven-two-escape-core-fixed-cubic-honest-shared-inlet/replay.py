#!/usr/bin/env python3
from itertools import combinations, permutations
import flint as F
import sympy as S
t,u,p,q,s,r,X=S.symbols("t u p q s r X")
P=lambda x:x**2-s*x+r
D=p*p-2*p*s+2*r
E0=S.Poly(-P(t)*u*(p-2*u)-t*P(u)*(2*t-p),u,t,p,s,r)
E1=S.Poly(-P(t)*p*p*(p-2*u)-t*P(p)*(3*p*p-4*p*(u+t)+6*u*t),u,t,p,s,r)
F0,R0=divmod(E0,S.Poly(t-u,u,t,p,s,r))
F1,R1=divmod(E1,S.Poly(p-t,u,t,p,s,r))
assert R0.is_zero and R1.is_zero
assert S.expand(S.resultant(F0.as_expr(),F1.as_expr(),u)-t*(3*p*p-4*p*s+6*r)*(D*t+p*r))==0
for z in [D*F1.as_expr().subs(t,-p*r/D)-2*p*r*(p-u)*P(p)]:
 assert S.cancel(z)==0
Z0=S.expand(P(p)*u*(3*p*p-4*p*(u+t)+6*u*t)-p*p*P(u)*(2*t-p))
Z2=P(p)*(-4*p+6*t)-p*p*(2*t-p)
assert S.expand(Z0-(u-p)*(Z2*u+p*r*(2*t-p)))==0
assert S.expand(F1.as_expr()-(2*u-p)*p*r-t*(2*u*(2*p*p-3*p*s+3*r)-p*(3*p*p-4*p*s+4*r)))==0
print("both regular: first three reads alone force the forbidden u=p")

pp=787
K=F.fmpz_mod_poly_ctx(pp);Z=K([0,1]);G=K([-1,20,-120,300,-330,132])
inners=[21,253,394,535,767]
assert G.degree()==5 and all(G(z)==0 and G.derivative()(z)!=0 for z in inners)
assert len({0,1,*inners})==7
def iv(x):return pow(x%pp,-1,pp)
def pr(nums):
    v=1
    for x in nums:v=v*x%pp
    return v
vs=[1,*inners]
base=[]
for al,ga in combinations(vs,2):
    ss=al+ga;rr=al*ga
    for p0 in inners:
        if p0 not in [al,ga]:
            base.append(3*p0*p0-4*p0*ss+6*rr)
assert pr(base)!=0
print("fixed normal-inlet scalar factor product",len(base),pr(base))
values={"first":[],"second":[]}
pivots={"first":[],"second":[]}
for al,ga in combinations(vs,2):
    ss=(al+ga)%pp;rr=al*ga%pp
    P=lambda X:(X*X-ss*X+rr)%pp
    for e in inners:
        if e in [al,ga]:continue
        for p0,a in permutations([x for x in inners if x not in [al,ga,e]],2):
            guards=[]
            t0=e
            a2=(P(p0)*(-4*p0+6*t0)-p0*p0*(2*t0-p0))%pp
            u0=-p0*rr*(2*t0-p0)*iv(a2)%pp
            lm=P(p0)*(3*p0*p0-4*p0*(u0+t0)+6*u0*t0)*iv(t0*p0*p0*(p0-2*u0))%pp
            g0=[a2,t0,p0,p0-2*u0,t0-u0,t0-p0,u0-p0,P(u0),P(p0),lm,2*t0-p0]
            C=(t0*p0*u0+((t0-p0)*(p0-2*u0)-p0*u0)*a)*iv(4*t0*(p0-2*u0))%pp
            R=(lm*a*a*(a-p0)+4*P(a)*C)%pp
            pivots["first"].append(pr(g0))
            values["first"].append(R)
            u1=e
            c0=2*u1*(2*p0*p0-3*p0*ss+3*rr)-p0*(3*p0*p0-4*p0*ss+4*rr)
            t1=-(2*u1-p0)*p0*rr*iv(c0)%pp
            lm=-P(t1)*iv(t1*t1)%pp
            g1=[c0,p0,t1,p0-2*u1,t1-u1,t1-p0,u1-p0,P(t1),P(p0),lm]
            C=(t1*p0*u1+((t1-p0)*(p0-2*u1)-p0*u1)*a)*iv(4*t1*(p0-2*u1))%pp
            R=(lm*a*a*(a-p0)+4*P(a)*C)%pp
            pivots["second"].append(pr(g1))
            values["second"].append(R)
for k in values:
    a,b=pivots[k],values[k]
    assert len(a)==len(b)==180 and pr(a)!=0 and pr(b)!=0
    print("exceptional",k,len(a),"guard product",pr(a),"no-second-quiet product",pr(b))

# Original first-three weighted taps and the grade-four reconstruction coefficient.
m=p/(2*(p-2*u)); rt=-1/t
ru=(2*t-p)/(t*(p-2*u));rp=(3*p*p-4*p*(u+t)+6*u*t)/(t*p*(p-2*u))
tap_u=(p-t)*(p-u)/(t-u)
tap_t=m*(p-t)-tap_u
assert S.cancel(tap_t*rt+tap_u*ru-(p*rp+1)/2)==0
vals=[-rt*t**3/4,
      m*(u-t)*rt*t**2-ru*u**3/4,
      tap_t*rt*t**2+tap_u*ru*u**2-rp*p**3/4]
leading=S.cancel(vals[0]/((t-u)*(t-p))+vals[1]/((u-t)*(u-p))+vals[2]/((p-t)*(p-u)))
q1=((t-p)*(p-2*u)-p*u)/(4*t*(p-2*u))
assert S.cancel(leading+(3*p*p-5*p*t-5*p*u+10*t*u)/(4*t*(p-2*u)))==0
assert S.cancel(q1-leading/5+p*p/(10*t*(p-2*u)))==0
print("seventh comparison reconstruction: independent hY^2 coefficients verified")
