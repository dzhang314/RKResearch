#!/usr/bin/env python3
"""Exact fixed homogeneous quartic gate for constant R, first honest12."""
from flint import nmod_poly
from sympy import Poly, symbols
P0, P1 = symbols("t0 t1")
DCO = (-1,20,-120,300,-330,132)
PRIMES = (181,479,1013,1549)
def check(p):
    poly=lambda a:nmod_poly(a,p)
    X=poly([0,1])
    J=lambda A:poly([0]+[int(a)*pow(j+1,-1,p)%p for j,a in enumerate(A.coeffs())])
    D=poly(list(DCO)); F=X*D; f=J(F); base=(X-1)*F
    root=sorted(x for x in range(p) if not D(x)); assert len(root)==5
    assert D.degree() == 5 and all(D.derivative()(x) and f(x) for x in root)
    assert set(root).isdisjoint({0,1})
    detprod, leadprod = 1, 1
    lam={}
    for z in root:
        L,r=divmod(base,X-z); assert not r and L(z)
        L*=pow(int(L(z)),-1,p); lam[z]=L
    for x in root:
        zs=[z for z in root if z!=x]
        P=D//(X-x); P*=pow(132,-1,p)
        sm={z: J(lam[z])-f*(J(lam[z])(x)/f(x)) for z in root}
        u={z:sm[x](z) for z in zs}
        assert all(u.values())
        forms={z:P0+z*P1 for z in zs}
        cleared=[]
        for ell in (0,1):
            acc=0
            for z in zs:
                wz=pow(int(u[z]*P.derivative()(z)),-1,p)*z**ell
                for y in zs:
                    term=forms[z]
                    for r in zs:
                        if r!=y:term*=forms[r]
                    acc+=wz*int(u[y]*sm[y](z))*term
            cleared.append(Poly(acc,P0,P1,modulus=p))
        as_uni=[poly([int(F.coeff_monomial(P0**j*P1**(4-j)))%p for j in range(5)]) for F in cleared]
        assert all(Q.degree() == 4 for Q in as_uni)
        det=int(as_uni[0].resultant(as_uni[1]))
        assert det
        detprod=detprod*det%p
        leadprod=leadprod*int(as_uni[0][4])*int(as_uni[1][4])%p
    return detprod, leadprod

if __name__=="__main__":
    for p in PRIMES:
        print(p,check(p))
