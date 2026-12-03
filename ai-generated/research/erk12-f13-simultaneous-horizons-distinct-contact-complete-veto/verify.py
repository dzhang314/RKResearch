"""Exact two-horizon scalar geometry from three original primitive constraints."""
from flint import arb,fmpq,arb_mat,ctx
import sympy as S
from fractions import Fraction as Q
ctx.prec=1200
Z,O=arb(0),arb(1)
def rat(q):
    a=Q(q);return fmpq(a.numerator,a.denominator)
def ar(q):return arb(rat(q))
def val(p,x):
    v=Z
    for c in reversed(p):v=v*x+c
    return v
def I(p,u=O):return sum((c*u**(j+1)/(j+1)for j,c in enumerate(p)),Z)
def mul(a,b):
    c=[Z]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):c[i+j]+=v*w
    return c
def nodal(cs):
    v=[O]
    for c in cs:v=mul(v,[-c,O])
    return v
def nz(u):
    assert 0 not in u,u
    return u
def close(u):
    assert 0 in u and u.rad()<ar("1e-55"),u

def jacobi():
    x=S.symbols("x")
    j=132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
    roots=S.Poly(j,x).intervals(eps=S.Rational(1,10**180))
    assert len(roots)==5 and all(0<a<=b<1 and m==1 for (a,b),m in roots)
    return [arb((rat(a)+rat(b))/2,(rat(b)-rat(a))/2)for (a,b),m in roots]

from itertools import permutations
def check():
    dets=[];signs=[]
    for h,e,u,v,a in permutations(jacobi()):
        F=nodal([Z,u,v])
        m=[I([Z]*j+F,h)for j in range(4)]
        d=nz(m[0]*m[2]-m[1]**2)
        dets.append(d)
        s=(m[0]*m[3]-m[1]*m[2])/d
        p=(m[1]*m[3]-m[2]**2)/d
        g=mul(mul([-h,O],F),[p,-s,O])
        signs.append(nz(I(g,e)))
    assert len(dets)==len(signs)==120
    d=min(abs(a).lower()for a in dets)
    v=min(abs(a).lower()for a in signs)
    assert d>ar("4.79e-11") and v>ar("1.22e-6")
    print("120 ordered exact Jacobi assignments; all two-h primitive solves live and all original e self integrals nonzero")
    print("outward smallest absolute pivot and forbidden e-self value",d.str(9),v.str(9))
if __name__=="__main__":check()
