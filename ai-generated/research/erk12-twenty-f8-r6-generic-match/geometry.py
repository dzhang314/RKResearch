"""Genuine meanful quartic rank-two scalar fit: exact equations and root contraction."""
from pathlib import Path
from fractions import Fraction
from math import prod
import json
import sys
from flint import arb, arb_mat, ctx, fmpq
ctx.prec=590
N=6

def rq(x):
    a=Fraction(x)
    return fmpq(a.numerator,a.denominator)
def B(x):
    return arb(rq(x))
one=arb(1)
zero=arb(0)
def nz(x):
    return not arb(x).contains(0)

class Jet:
    __slots__=("v","d")
    def __init__(self,v,d=None):
        self.v=arb(v); self.d=(zero,)*N if d is None else tuple(d)
    @classmethod
    def c(cls,v):
        return v if isinstance(v,cls) else cls(v)
    def __add__(a,b):
        b=Jet.c(b)
        return Jet(a.v+b.v,(x+y for x,y in zip(a.d,b.d,strict=True)))
    __radd__=__add__
    def __neg__(a):return Jet(-a.v,(-x for x in a.d))
    def __sub__(a,b):return a+-Jet.c(b)
    def __rsub__(a,b):return Jet.c(b)+-a
    def __mul__(a,b):
        b=Jet.c(b)
        return Jet(a.v*b.v,(a.v*y+x*b.v for x,y in zip(a.d,b.d,strict=True)))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=Jet.c(b)
        assert nz(b.v)
        v=a.v/b.v
        return Jet(v,((x-v*y)/b.v for x,y in zip(a.d,b.d,strict=True)))
    def __rtruediv__(a,b):return Jet.c(b)/a
    def __pow__(a,i):
        assert isinstance(i,int) and i>=0
        if i==0:return Jet(one)
        return Jet(a.v**i,(i*a.v**(i-1)*x for x in a.d))

def mul(a,b):
    z=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): z[i+j]+=x*y
    return z
def nod(xs):
    out=[1]
    for x in xs:out=mul(out,[-x,1])
    return out
def ev(p,x):
    a=x*0
    for c in p[::-1]:a=a*x+c
    return a
def prim(p):
    # All caller polynomials include a typed coefficient; recover a typed 1.
    typed=next(c for c in p if not isinstance(c,int))
    O=typed*0+1
    return [0]+[O*x/(j+1) for j,x in enumerate(p)]
def p4(y):return (((y-2)*y+4*(y*0+1)/3)*y-(y*0+1)/3)*y+(y*0+1)/42
def p5(y):return ((((y-5*(y*0+1)/2)*y+25*(y*0+1)/11)*y-10*(y*0+1)/11)*y+5*(y*0+1)/33)*y-(y*0+1)/132
def S(y):return y*y*(y-1)**2
def Sp(y):return 2*y*(y-1)*(2*y-1)
def J(y):return y**5/5-y**4/2+y**3/3

def system(y,more=False):
    O=y[0]*0+1
    r,t,*rest=y
    R=p4(r)/p5(r); T=p4(t)/p5(t)
    epsilon=(t-r)/(R-T); z=r+epsilon*R
    nu=132*p5(r)*(z+22*O*epsilon/7)/(1+44*O*epsilon/7)
    k=(nu/30-J(r))/S(r)
    primitive=lambda v:J(v)+k*S(v)-(1+k*Sp(r)/S(r))*S(v)*(v-r)
    g=[(v-z)*p5(v)+epsilon*p4(v) for v in rest]
    g.append(p5(r)*primitive(t)-p5(t)*primitive(r))
    x=[1-v for v in y]; c,a,b=x[3:]
    D=O/20-(a+b)/12+a*b/6
    Nm=O/30-(a+b)/20+a*b/12
    f=mul(nod([O*0,O,a,b]),[-Nm,D])
    P=prim(f)
    F,G,H=[ev(P,v)/p5(v) for v in (c,a,b)]
    g.append((F-G)/(c-a)-(G-H)/(a-b))
    if not more:return g
    return x,epsilon,z,nu,k,f

def compute_center():
    import mpmath as m
    m.mp.dps=125
    seed=("0.07656900492284197","0.1557346533988218","0.5062061835946754",
          "0.916001124590985","0.2792462269981236","0.7373427477359817")
    rr=m.findroot(lambda *v:system(v),tuple(map(m.mpf,seed)),
                   tol=m.mpf("1e-113"),maxsteps=45)
    return [m.nstr(v,104) for v in rr]

def certify():
    q=json.loads((Path(__file__).resolve().parent/"center.json").read_text())
    weights=list(map(rq,q))
    rad=rq("1e-68")
    center=[arb(w) for w in weights]
    space=[arb(w,rad) for w in weights]
    assert all(s.contains(w-rad) and s.contains(w+rad) for s,w in zip(space,weights,strict=True))
    def AD(box):
        return system([Jet(b,[arb(i==j) for j in range(N)]) for i,b in enumerate(box)])
    cn=AD(center)
    d=arb_mat([list(g.d) for g in cn])
    W=d.inv()
    # Midpoints are exact dyadic rationals; they are only preconditioner proposals.
    C=arb_mat([[W[i,j].mid() for j in range(N)] for i in range(N)])
    assert all(C[i,j].is_exact() for i in range(N) for j in range(N))
    assert nz(C.det())
    Fa=AD(space)
    CJ=C*arb_mat([list(g.d)for g in Fa])
    drift=C*arb_mat([[g.v]for g in cn])
    r0=max(abs(drift[i,0]).upper() for i in range(N))/arb(rad)
    r1=max(sum(abs(arb(i==j)-CJ[i,j]) for j in range(N)).upper() for i in range(N))
    assert r0< B("1e-29") and r1<B("1e-60")
    assert r0+r1<1
    print("Exact six-dimensional rational box: scaled displacement <1e-29; contraction <1e-60.",flush=True)
    x,e,z,nu,k,f=system(space,True)
    assert all(0<v<1 for v in space)
    assert all(abs(u-v)>B("1/30") for i,u in enumerate(space) for v in space[i+1:])
    assert all(nz(p5(v)) for v in space)
    assert nz(e) and nz(1+44*e/7) and nz(k)
    print("All six real clocks interior/separated; guards epsilon, QI, and the genuine non-S rank-two tilt pass.")
    return space

def main():
    if "--center" in sys.argv:
        print(json.dumps(compute_center(),indent=2))
    else:
        certify()
if __name__=="__main__":
    main()
