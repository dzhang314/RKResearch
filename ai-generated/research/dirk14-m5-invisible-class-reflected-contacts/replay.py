#!/usr/bin/env python3
"""Exact split-root census for the four fixed invisible-pole contact rows."""
from itertools import permutations
from math import isqrt, prod

D = [1, -27, 225, -825, 1485, -1287, 429]
G = [0] + D
EXPECTED = {
    202751: ([8122,39185,86172,116580,163567,194630], (95333,194410,19999)),
    202987: ([9318,19286,22445,180543,183702,193670], (166088,66834,149393)),
}

def run(p):
    assert all(p % i for i in range(2,isqrt(p)+1))
    assert D[-1] % p
    inv = lambda z: pow(z%p,-1,p)
    assert all(inv(i) for i in range(1,15))

    def ev(f,x):
        t=0
        for c in reversed(f):
            t=(t*x+c)%p
        return t
    def mul(a,b):
        r=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                r[i+j]=(r[i+j]+x*y)%p
        return r
    def hull(xs):
        h=[1]
        for x in xs:
            h=mul(h,[-x,1])
        return h
    def J(f,x):
        return sum(c*pow(x,i+1,p)*inv(i+1) for i,c in enumerate(f))%p
    def det(A):
        a=[list(row) for row in A]
        d=1
        for i in range(len(a)):
            j=next((j for j in range(i,len(a)) if a[j][i]%p),None)
            if j is None:
                return 0
            if i!=j:
                a[i],a[j]=a[j],a[i]
                d=-d
            pivot=a[i][i]%p
            d=d*pivot%p
            for j in range(i+1,len(a)):
                f=a[j][i]*inv(pivot)%p
                for k in range(i+1,len(a)):
                    a[j][k]=(a[j][k]-f*a[i][k])%p
        return d

    roots=[x for x in range(p) if ev(D,x)==0]
    assert roots == EXPECTED[p][0]
    assert 0 not in roots and 1 not in roots
    assert [c%p for c in D] == [(D[-1]*c)%p for c in hull(roots)]
    assert set(roots) == {(1-r)%p for r in roots}
    actual_grid=roots+[0,1]
    R=roots+[1]
    Gprime=[i*c for i,c in enumerate(G)][1:]
    V={}
    for y in R:
        r=(1-y)%p
        card=hull(x for x in actual_grid if x!=r)
        beta=J(card,1)*inv(ev(card,r))%p
        assert beta
        gp=ev(Gprime,r)
        assert gp
        V[y]=[pow(r,j,p)*gp*beta%p for j in range(5)]

    doubling=[(a-2*b)%p for a,b in permutations(R,2)]
    assert len(doubling)==42 and all(doubling)
    doubling_product=prod(doubling)%p
    leading_product=1
    fixed_evaluation_product=1
    count=0
    for A in permutations(R,5):
        a,b=A[:2]
        f=[(a**3*(a-2*b)*va+b**3*(2*a-b)*vb)%p for va,vb in zip(V[a],V[b])]
        matrix=[f]
        for j in (3,4,5):
            X=A[:j]
            Pj=hull([0]+list(X))
            weight=[J(Pj,x)*inv(prod((x-z)%p for z in X if z!=x))%p for x in X]
            matrix.append([sum(w*V[x][u] for w,x in zip(weight,X))%p for u in range(5)])
        cof=[(-1)**j*det([r[:j]+r[j+1:] for r in matrix])%p for j in range(5)]
        assert all(sum(x*y for x,y in zip(r,cof))%p==0 for r in matrix)
        assert cof[-1], (p,A,"leading cofactor")
        leading_product=leading_product*cof[-1]%p
        for x in roots+[0]:
            v=ev(cof,x)
            assert v, (p,A,x,"fixed root")
            fixed_evaluation_product=fixed_evaluation_product*v%p
        count+=1
    assert count==2520
    answer=(doubling_product,leading_product,fixed_evaluation_product)
    assert answer==EXPECTED[p][1], (p,answer)
    print(p,"42 no-doubling; 2520 leading; 17640 fixed evaluations:",
          *answer)

if __name__=="__main__":
    for prime in EXPECTED:
        run(prime)
