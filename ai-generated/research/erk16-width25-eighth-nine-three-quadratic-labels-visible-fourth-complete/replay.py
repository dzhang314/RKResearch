#!/usr/bin/env python3
from itertools import combinations
from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx

def grid(x,n):
    q=(x*(x-1))**n
    for _ in range(n+1):
        q=q.derivative()
    assert q.degree()==n-1
    return q/q[n-1]

def main():
    p=103
    X=fmpq_poly([0,1])
    for n,width,extension,expected in ((8,4,4,140),(7,2,6,75)):
        k=fq_default_ctx(p,extension,"w")
        poly=fq_default_poly_ctx(k)
        x=poly.gen()
        rational=grid(X,n)
        assert all((X*(1-X)*rational*X**i).integral()(1)==0 for i in range(n-1))
        assert all(int(c.denominator)%p for c in rational)
        actual=grid(x,n)
        assert actual==poly([k(int(c.numerator)%p)/k(int(c.denominator)%p) for c in rational])
        roots=[r for r,m in actual.roots() if m==1]
        z,one=k(0),k(1)
        assert len(roots)==n-1 and len(set(roots))==n-1 and z not in roots and one not in roots
        count=0
        for subset in combinations(roots,width):
            Q=x
            for r in subset:
                Q*=x-r
            for a in [one]+[r for r in roots if r not in subset]:
                stop=sum((Q[j]*a**(j+1)/k(j+1) for j in range(Q.degree()+1)),z)
                assert stop!=z,(n,subset,a)
                count+=1
        assert count==expected
        print(f"Degree-{n-1} Jacobi grid: prime 103, split degree {extension}, {count}/{count} nonzero stopped integrals.")

if __name__=="__main__":
    main()
