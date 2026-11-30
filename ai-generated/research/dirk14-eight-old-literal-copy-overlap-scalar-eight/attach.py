"""Exact quintic attachment to the eight-row physical reverse prefix."""
import importlib.util
import json
from pathlib import Path
from math import prod
import sympy as S
from flint import arb as B, arb_poly as P, ctx

HERE=Path(__file__).resolve().parent
ctx.dps=200
spec=importlib.util.spec_from_file_location("shared_eighth",HERE.parent/"dirk14-eight-old-literal-copy-overlap-eight"/"replay.py")
e8=importlib.util.module_from_spec(spec)
spec.loader.exec_module(e8)
F=e8.F
Q=S.Rational
T0=S.Symbol("X")
one=B(1)
hull=P.from_roots
b=lambda z:B(str(z))

def nz(x):
    assert 0 not in x,x
    return x
def bracket(f,a,c):
    sign=lambda x:1 if x>0 else -1 if x<0 else 0
    sa,sc=sign(f(a)),sign(f(c))
    assert sa*sc==-1,(sa,sc,a,c)
    while c-a>Q(1,10**115):
        m=(a+c)/2
        sm=sign(f(m))
        assert sm!=0
        if sm==sa:a=m
        else:c=m
    return b((a+c)/2)+B(0,b((c-a)/2).upper())

def main():
    L,yy,hh,AA,*_,DD=e8.exact_eighth()
    K=L.base
    def ba(z):
        if not isinstance(z,F.Elt):
            return b(z)
        assert z.K is K or z.K is L
        x=e8.tt if z.K is K else DD
        return ba(z.a)+x*ba(z.b)
    # Large negative exterior scale: no new interior clock collisions.
    s=-10**9
    y=yy[2:]
    h=hh[2:]
    x=[s*q for q in y]
    n=len(y)
    assert n==6 and all(ba(q)<s for q in x)
    dy=[prod(q-a for j,a in enumerate(y) if i!=j) for i,q in enumerate(y)]
    weights=[-p/(d*l) for p,d,l in zip(y,h,dy)]
    normalized=[sum(w*q**j for w,q in zip(weights,y)) for j in range(6)]
    nz(ba(normalized[-1]))
    acts=[L(Q(s)**(j-4))*c for j,c in enumerate(normalized)]
    mu=lambda j:L(Q(1,j+3)-Q(1,j+4)-s*(Q(1,j+2)-Q(1,j+3)))
    G=[[mu(j+k) for k in range(6)] for j in range(6)]
    cc=F.mat_solve(G,acts)
    gamma=cc[-1]
    nz(ba(gamma))
    for j in range(6):
        assert sum(c*mu(j+k) for k,c in enumerate(cc))==acts[j]
    actual=P([ba(c/gamma) for c in cc])
    refJ=S.Poly(S.jacobi(5,1,1,2*T0-1),T0,domain=S.QQ)
    brackets=refJ.intervals(eps=Q(1,10**6))
    assert len(brackets)==5 and all(m==1 for (a,c),m in brackets)
    roots=[]
    for (a,c),_ in brackets:
        a,c=a-Q(1,10**4),c+Q(1,10**4)
        assert 0<a<c<1
        rr=bracket(lambda q:actual(b(q)),a,c)
        nz(actual.derivative()(rr))
        roots.append(rr)
    assert all(q<r for q,r in zip(roots,roots[1:]))
    old=roots[0]
    all_new=[ba(q) for q in x]+roots[1:]
    all_scalar=[B(0),B(1),B(s),*all_new,old]
    assert len(all_new)==10 and len(all_scalar)==14
    masses=[]
    for i,r in enumerate(all_scalar):
        other=[q for j,q in enumerate(all_scalar) if j!=i]
        card=nz(hull(other).integral()(1))
        masses.append(nz(card/prod(nz(r-q) for q in other)))
    assert all(0 in sum(w*q**j for w,q in zip(masses,all_scalar))-one/(j+1) for j in range(14))
    # The actual equality follows from the exact moment tests. This outward
    # computation independently checks all six original physical amplitudes.
    Bh=hull([B(1),B(s),old])
    Kp=hull(all_new)
    for i,q in enumerate(all_new[:6]):
        assert 0 in masses[i+3]*ba(h[i])*ba(gamma)*Bh(q)*Kp.derivative()(q)-1
    for q in all_new[6:]:
        nz(Bh(q)*Kp.derivative()(q))
    nz(masses[2]/2)
    a,b1=B(1-s),one-old
    ratio=nz(b1/a)
    for p in [ratio+1,ratio-1,3*ratio-2,16*ratio-5,
              5*ratio*ratio-5*ratio+1,32*ratio*ratio-32*ratio+7]:
        nz(p)
    Fwd=hull([B(0),a,b1])
    div=nz((Fwd*Fwd).derivative()(one-roots[-1]))
    data=json.loads((HERE.parent/"dirk13-two-free-copy-eight-bank/generic-eight.json").read_text())
    def rat(pair):
        n,d=map(P,pair)
        return n(ratio)/nz(d(ratio))
    A=[[a*rat(pair) for pair in row] for row in data["A"]]
    D=[[rat(pair)/a**j for pair in row] for j,row in enumerate(data["D"])]
    c=[a*rat(pair) for pair in data["c"]]
    assert all(A[i][j].is_zero() for i in range(8) for j in range(i+1,8))
    assert all(0 in sum(row)-v for row,v in zip(A,c))
    for i in [0,5,7]:
        for j in range(8):
            assert 0 in sum(D[k][j]*c[i]**k for k in range(6))-int(i==j)
            assert 0 in sum(D[k][j]*c[i]**(k+1)/(k+1) for k in range(6))-A[i][j]
    print("Six exact moment equations, strict nonzero leading-scale moment:",ba(normalized[-1]).str(14))
    print("Five simple actual quintic roots:",*[q.str(12) for q in roots])
    print("X scale -10^9; 14 scalar sites and 15 live physical weights; 6 actual existing h values bind.")
    print("True old bank ratio",ratio.str(12),"earliest restore divisor",div.str(12),
          "; four causal reverse rows still unsolved.")
if __name__=="__main__":
    main()
