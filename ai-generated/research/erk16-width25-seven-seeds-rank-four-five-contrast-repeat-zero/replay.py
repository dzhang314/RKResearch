#!/usr/bin/env python3
"""Fixed-grid five-contrast rank with the numerical endpoint at a reverse stop."""
from itertools import combinations
from flint import fq_default_ctx, fq_default_poly_ctx


def check(prime, degree):
    F = fq_default_ctx(prime,degree,'w')
    K = fq_default_poly_ctx(F)
    X = K.gen()
    beta = X*(1-X)
    f = beta**8
    for _ in range(7):
        f = f.derivative()
    D,r = divmod(f,beta)
    assert r.is_zero()
    D /= D[7]
    roots = [t for t,m in D.roots() if m==1]
    assert len(roots)==7 and all(t!=0 and t!=1 for t in roots)
    iv = [F(0)] + [F(pow(k,-1,prime)) for k in range(1,17)]

    def I(q,t):
        return sum((q[i]*t**(i+1)*iv[i+1] for i in range(q.degree()+1)),F(0))

    counts = [0,0]
    for ids in combinations(range(7),4):
        Q0 = K(1)
        for j,t in enumerate(roots):
            if j not in ids:
                Q0 *= X-t
        for j in ids:
            for k,(a,b) in enumerate(((F(1),roots[j]),(roots[j],F(1)))):
                col0,col1 = (
                    [I(X*q,a), I(X**2*q,a), I(X*(X-a)*q,b)]
                    for q in (Q0,X*Q0)
                )
                assert any(col0[i]*col1[j]-col0[j]*col1[i]!=0
                           for i,j in combinations(range(3),2))
                counts[k] += 1
    assert counts==[140,140]
    print('prime',prime,'split degree',degree,'endpoint latest/previous',counts,'full ranks')


if __name__=='__main__':
    check(103,4)
    check(1033,1)
