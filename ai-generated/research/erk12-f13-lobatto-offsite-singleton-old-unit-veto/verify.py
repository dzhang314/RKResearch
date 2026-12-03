"""Outward signed Jacobi placement screen from literal strict F11 + F13 columns."""
from itertools import permutations
from flint import arb,fmpq,ctx
import sympy as S

ctx.prec=720
Z,O=arb(0),arb(1)
x=S.symbols("X")
J=132*x**5-330*x**4+300*x**3-120*x**2+20*x-1
def fq(a):return fmpq(int(S.numer(a)),int(S.denom(a)))
def intervals(J):
    z=S.Poly(J,x).intervals(eps=S.Rational(1,10**138))
    assert len(z)==5 and all(0<a<=b<1 and m==1 for (a,b),m in z)
    z=[[fq(a),fq(b)]for (a,b),m in z]
    return [arb((a+b)/2,(b-a)/2)for a,b in z]
R=intervals(J)
def I(p,u):return sum((c*u**(j+1)/(j+1)for j,c in enumerate(p)),Z)
def mul(a,b):
    c=[Z]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):c[i+j]+=v*w
    return c
def nodal(cs):
    P=[O]
    for s in cs:P=mul(P,[-s,O])
    return P
def det(v,w):return v[0]*w[1]-v[1]*w[0]
def nz(v):
    assert 0 not in v,v
    return v
def fixed(h,e,u,v,a,case):
    p=a if case==0 else O
    K=nodal([Z,h,u,v,p])
    q=I([Z]+K,e)/nz(I(K,e))
    L=nodal([Z,u,p,q])
    d=det([I(L,u),I([Z]+L,u)],[I(L,v),I([Z]+L,v)])
    return d,q

if __name__=="__main__":
    out=[fixed(*rs,1)[0]for rs in permutations(R)]
    assert len(out)==120 and all(0 not in v for v in out)
    m=min(abs(a).lower()for a in out)
    assert m>arb("1.28e-11")
    print("one offsite nonterminal with old unit terminal: 120 exact ordered old sets; literal primitive gates incompatible")
    print("absolute causal determinant >",m.str(6))
