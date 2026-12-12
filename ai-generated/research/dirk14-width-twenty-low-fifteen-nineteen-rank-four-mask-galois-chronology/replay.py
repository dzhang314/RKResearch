#!/usr/bin/env python3
"""Verify the factor-degree witnesses for the eight-weight proper hull 2 L8 + L7."""
from math import comb,prod
import sys


def leg(n):
    return [(-1)**(n+j)*comb(n,j)*comb(n+j,j) for j in range(n+1)]


coefficients=[2*a+b for a,b in zip(leg(8),leg(7)+[0])]
factors={
    17:([4,1],[15,15,0,0,15,16,8,1]),
    47:([44,29,19,23,39,3,28,40,1],),
    89:([37,1],[33,50,1],[86,6,16,18,10,1])}
degrees={17:(1,7),47:(8,),89:(1,2,5)}


def verify(direct):
    for p in (17,47,89):
        if direct:
            from flint import nmod_poly
            f=nmod_poly(coefficients,p)
            X=nmod_poly([0,1],p)
            fs=tuple(nmod_poly(a,p) for a in factors[p])
            assert f==f[8]*prod(fs) and len(set(map(str,fs)))==len(fs)
            for g in fs:
                n=g.degree()
                if n==1:
                    continue
                assert X.pow_mod(p**n,g)==X
                k=4 if n==8 else 1
                assert (X.pow_mod(p**k,g)-X).gcd(g).degree()==0
            ds=tuple(sorted(g.degree() for g in fs))
        else:
            from sympy import Poly,symbols
            X=symbols("X")
            f=Poly.from_list(coefficients[::-1],X,modulus=p)
            _,fs=f.factor_list()
            assert all(m==1 for _,m in fs)
            ds=tuple(sorted(g.degree() for g,m in fs))
        assert f.degree()==8 and ds==degrees[p],(p,ds)
    print("Eight-weight group witness 2 L8 + L7: 17 (1,7), 47 (8), 89 (1,2,5).")


if __name__=="__main__":
    assert sys.argv[1:] in ([],["direct"])
    verify(bool(sys.argv[1:]))
