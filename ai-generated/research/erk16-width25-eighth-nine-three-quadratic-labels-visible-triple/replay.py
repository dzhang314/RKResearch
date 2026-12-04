#!/usr/bin/env python3
"""Exact scalar replay at the first nonorigin clean site."""
from itertools import combinations
from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx

def interior_grid(x):
    # The degree-eight shifted Legendre polynomial, then its derivative.
    w = (x*(x-1))**8
    for _ in range(9):
        w = w.derivative()
    assert w.degree()==7
    return w/w[7]

def main():
    p=103
    k=fq_default_ctx(p,4,"w")
    poly=fq_default_poly_ctx(k)
    x=poly.gen()
    X=fmpq_poly([0,1])
    grid=interior_grid(X)
    assert all((X*(1-X)*grid*X**i).integral()(1)==0 for i in range(7))
    g=interior_grid(x)
    assert all(int(c.denominator)%p for c in grid)
    assert g==poly([k(int(c.numerator)%p)/k(int(c.denominator)%p) for c in grid])
    roots=[r for r,m in g.roots() if m==1]
    assert len(roots)==7 and len(set(roots))==7 and k(0) not in roots and k(1) not in roots
    inverses=[k(0)]+[k(pow(i,-1,p)) for i in range(1,17)]
    n=0
    for subset in combinations(roots,4):
        r=poly(1)
        for a in subset: r*=x-a
        q=x*r
        for a in roots:
            if a in subset: continue
            stop=sum((q[i]*inverses[i+1]*a**(i+1) for i in range(q.degree()+1)),k(0))
            assert stop!=0,(subset,a)
            n+=1
    assert n==105
    print("Ordinary fixed-grid degree-seven Jacobi polynomial: exact beta moments.")
    print("Prime 103, degree-four extension: all 7 roots simple and away from 0 and 1.")
    print("Nonzero integrals of X times a four-root factor at a complementary root: 105/105.")

if __name__=="__main__":
    main()
