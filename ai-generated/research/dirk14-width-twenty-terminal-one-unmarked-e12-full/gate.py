"""Exact independent Gauss clean-column checks and the original rank ledger."""
from math import prod
import sys
import sympy as s
mode=sys.argv[1]
assert mode in ("fast","direct")
L=[-1,56,-756,4200,-11550,16632,-12012,3432]

def mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]+=x*y
    return out

def val(a,x,p):
    v=0
    for q in reversed(a):
        v=(v*x+q)%p
    return v

if mode=="fast":
    x=s.Symbol("x")
    ell=s.Poly(s.legendre(7,2*x-1),x)
    assert list(reversed(ell.all_coeffs()))==L
for p,answer in ((643,326),(673,125),(1321,72)):
    assert s.isprime(p) and L[-1]%p and 420%p
    roots=[r for r in range(p) if not val(L,r,p)]
    assert len(roots)==7 and 0 not in roots and 1 not in roots
    P=[L[-1]]
    for r in roots:
        P=mul(P,[-r,1])
    assert [v%p for v in P]==[v%p for v in L]
    vals=[]
    for b in roots:
        if mode=="fast":
            Q,rem=s.Poly(ell,x,modulus=p).div(s.Poly(x-b,x,modulus=p))
            assert rem.is_zero
            J=s.Poly(sum(int(c)*pow(j+1,-1,p)*x**(j+1) for (j,),c in Q.terms()),x,modulus=p)
            vals.extend(int(J.eval(a))%p for a in roots if a!=b)
        else:
            Q=[L[-1]]
            for a in roots:
                if a!=b:
                    Q=mul(Q,[-a,1])
            assert len(Q)==7
            C=[0]+[v*(420//(j+1)) for j,v in enumerate(Q)]
            vals.extend(val(C,a,p)*pow(420,-1,p)%p for a in roots if a!=b)
    assert len(vals)==42 and all(vals) and prod(vals)%p==answer
    print(p,roots,"42 fixed ordered off-diagonal primitive product",answer)
assert list(range(13,19))==list(range(13,13+6))
assert [j-1 for j in range(2,8)]==[1,2,3,4,5,6]
assert 20-13+7==14 and 20-14-1==5
