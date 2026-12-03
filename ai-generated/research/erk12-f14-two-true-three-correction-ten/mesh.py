"""Exact causal quartics for the genuine three-correction head."""
from flint import arb,fmpq,ctx
from fractions import Fraction as Q
import sympy as S
ctx.prec=1200
Z,O=arb(0),arb(1)
def rat(q):
    p=Q(q);return fmpq(p.numerator,p.denominator)
def ar(q):return arb(rat(q))
def nz(v):
    assert 0 not in v,v
    return v
def zero(v):
    v=arb(v)
    assert 0 in v and v.rad()<ar("1e-46"),v
def val(p,x):
    o=Z
    for a in reversed(p):o=o*x+a
    return o
def I(p,x=O):return sum((a*x**(j+1)/(j+1)for j,a in enumerate(p)),Z)
def mul(p,q):
    o=[Z]*(len(p)+len(q)-1)
    for j,a in enumerate(p):
        for k,b in enumerate(q):o[j+k]+=a*b
    return o
def nodal(xs):
    p=[O]
    for x in xs:p=mul(p,[-x,O])
    return p
x=S.symbols("X")
L=S.Poly((24640*x**4-52220*x**3+37070*x**2-9980*x+793)/24640,x)
ZQ=S.Poly(9240*x**4-28980*x**3+32570*x**2-15202*x+2379,x)
def iso(f,k):
    rs=f.intervals(eps=S.Rational(1,10**180))
    assert len(rs)==k and all(m==1 and 0<a<b<1 for (a,b),m in rs)
    return [arb((rat(a)+rat(b))/2,(rat(b)-rat(a))/2)for (a,b),m in rs]
def mesh(emit=False,choice=0):
    f=x*L.as_expr();E=S.Rational(1,2)
    def i(p,t):return S.integrate(p,(x,0,t))
    assert i(f,1)==i(x*f,1)==i((x-1)*f,E)==i(x*(x-1)*f,E)==0
    assert S.expand(i((x-1)*(x-E)*f,x)-x*x*(2*x-1)**2*ZQ.as_expr()/295680)==0
    w=ar("4/5")
    rr=[w*c for c in iso(L,4)]
    h,e=w,w/2
    z=iso(ZQ,2)[choice]*w
    from itertools import combinations
    for a,b in combinations([Z]+rr+[h,e,z,O],2):nz(a-b)
    if emit:
        print("exact rational four rough-root polynomial and two true last-horizon options")
        print("actual h e z",h.str(20),e.str(20),z.str(20))
        print("raw-independent four old clocks",*[v.str(20)for v in rr])
    return rr,h,e,z

if __name__=="__main__":mesh(True)
