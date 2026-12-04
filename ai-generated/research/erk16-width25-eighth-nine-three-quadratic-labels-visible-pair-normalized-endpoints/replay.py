#!/usr/bin/env python3
from itertools import combinations
from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx

def grid(x):
    q = (x*(x-1))**8
    for _ in range(9):
        q=q.derivative()
    assert q.degree()==7
    return q/q[7]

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
    counts={}
    for size in (3,4,5):
        for subset in combinations(roots,size):
            Q=poly(1)
            for r in subset:
                Q*=x-r
            for a in [one]+[r for r in roots if r not in subset]:
                moments=[sum((Q[i]*a**(i+j+2)/k(i+j+2) for i in range(size+1)),z)
                         for j in range(3 if size==3 else 1)]
                assert moments[0]!=z,(size,subset,a)
                counts[size]=counts.get(size,0)+1
                if size==3:
                    m0,m1,m2=moments
                    assert m0*m2-m1*m1!=z,(subset,a)
                    counts["linear"]=counts.get("linear",0)+1
    assert counts=={3:175,4:140,5:63,"linear":175}
    print("Prime 103, degree-four extension: all seven fixed roots simple, away from both endpoints.")
    for size in (3,4,5):
        print(f"Fixed degree {size}: {counts[size]}/{counts[size]} exact nonzero stopped integrals.")
    print("Unknown linear factor on fixed cubic: 175/175 exact nonzero two-moment determinants.")

if __name__=="__main__":
    main()
