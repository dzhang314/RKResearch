#!/usr/bin/env python3
from itertools import combinations
from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx

def grid(x):
    a=(x*(x-1))**8
    for _ in range(9):
        a=a.derivative()
    assert a.degree()==7
    return a/a[7]

def main():
    p=103
    k=fq_default_ctx(p,4,"w")
    poly=fq_default_poly_ctx(k)
    x=poly.gen()
    X=fmpq_poly([0,1])
    rational=grid(X)
    assert all((X*(1-X)*rational*X**j).integral()(1)==0 for j in range(7))
    assert all(int(c.denominator)%p for c in rational)
    actual=grid(x)
    assert actual==poly([k(int(c.numerator)%p)/k(int(c.denominator)%p) for c in rational])
    roots=[r for r,m in actual.roots() if m==1]
    z,one=k(0),k(1)
    assert len(roots)==7 and len(set(roots))==7 and z not in roots and one not in roots
    cases={}
    for kind,card,extra in (("quartic",4,poly(1)),("cubic times (X-1)",3,x-1)):
        for S in combinations(roots,card):
            Q=x*extra
            for f in S: Q*=x-f
            for a in [r for r in roots if r not in S]+([one] if card==4 else []):
                stop=sum((Q[j]*a**(j+1)/k(j+1) for j in range(Q.degree()+1)),z)
                assert stop!=z,(kind,S,a)
                idx=(kind,"endpoint" if a==one else "interior")
                cases[idx]=cases.get(idx,0)+1
    assert cases=={("quartic","interior"):105,("quartic","endpoint"):35,
                   ("cubic times (X-1)","interior"):140}
    print("Prime 103, degree-four extension: seven simple interior-grid roots, distinct from both endpoints.")
    for (kind,location),n in sorted(cases.items()):
        print(f"{kind}, {location}: {n}/{n} nonzero stopped integrals.")

if __name__=="__main__":
    main()
