#!/usr/bin/env python3
"""Exact fixed quadratic contact and two-direction independence."""
from math import comb, isqrt
D=[1,-27,225,-825,1485,-1287,429]
assert [(-1)**i*sum(D[j]*comb(j,i) for j in range(i,7)) for i in range(7)]==D
for p in (1237,1361,202751,202987):
    assert p>7 and 429%p and all(p%d for d in range(2,isqrt(p)+1))
    def S(a,b):return (a[0]+b[0])%p,(a[1]+b[1])%p
    def N(a,b):return (a[0]-b[0])%p,(a[1]-b[1])%p
    def M(a,b):return (a[0]*b[0]+6*a[1]*b[1])%p,(a[0]*b[1]+a[1]*b[0])%p
    def V(x):return x%p,0
    def powr(x,n):
        a=V(1)
        for _ in range(n):a=M(a,x)
        return a
    def evalD(x):
        a=V(0)
        for c in reversed(D):a=S(M(a,x),V(c))
        return a
    def norm(a):return (a[0]*a[0]-6*a[1]*a[1])%p
    A=M((6,1),V(pow(10,-1,p)))
    B=M((6,-1),V(pow(10,-1,p)))
    aw=M(powr(A,3),N(M(V(2),B),A))
    bw=M(powr(B,3),N(M(V(2),A),B))
    grid=[v for v in range(p) if evalD(V(v))==V(0)]
    assert len(grid)==6 and 0 not in grid and 1 not in grid
    products=[1]*6
    for rho in grid+[1]:
        v=norm(evalD(M(V(rho),A)))
        assert v
        products[0]=products[0]*v%p
    for rho in grid:
        marks=[(M(V(rho),A),M(V(rho),B)),
               (N(V(1),M(V(1-rho),A)),N(V(1),M(V(1-rho),B)))]
        rows=[]
        for i,(x,y) in enumerate(marks):
            F=M(M(evalD(x),bw),N(y,V(rho)))
            G=M(M(evalD(y),aw),N(x,V(rho)))
            H=[N(M(F,powr(y,j)),M(G,powr(x,j))) for j in range(2)]
            # Independent evaluation at polynomials 1 and t in conjugate order.
            f=M(M(evalD(y),aw),N(x,V(rho)))
            g=M(M(evalD(x),bw),N(y,V(rho)))
            assert H==[N(g,f),N(M(y,g),M(x,f))]
            n=norm(H[0])
            assert n
            products[1+i]=products[1+i]*n%p
            for z in grid+[0,1]:
                n=norm(N(H[1],M(V(z),H[0])))
                assert n
                products[3+i]=products[3+i]*n%p
            rows.append(H)
        d=N(M(rows[0][0],rows[1][1]),M(rows[1][0],rows[0][1]))
        n=norm(d)
        assert n
        products[5]=products[5]*n%p
    print(p,"fixed heads; two constant tests; two 48-pole tests; two-sided rank",products)
