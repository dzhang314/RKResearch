#!/usr/bin/env python3
"""Exact finite probes for the stage-intertwiner covariance band; no I/O."""
from fractions import Fraction as F
from functools import cache
from math import prod
from random import Random


def dot(x, y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def act(A, v):
    return [dot(row,v) for row in A]


def mul(A, B):
    columns = [act(A, c) for c in zip(*B,strict=True)]
    return [list(row) for row in zip(*columns,strict=True)]


def had(x, y):
    return [a*b for a,b in zip(x,y,strict=True)]


def sub(x, y):
    return [a-b for a,b in zip(x,y,strict=True)]


def cov(S, u, v):
    return sub(had(act(S,u),act(S,v)), act(S,had(u,v)))


def identity(n):
    return [[F(i==j) for j in range(n)] for i in range(n)]


def shear(n, i, j, t):
    S, inverse = identity(n), identity(n)
    S[j][i], S[j][j] = 1-t, t
    inverse[j][i], inverse[j][j] = (t-1)/t, 1/t
    assert mul(S,inverse)==mul(inverse,S)==identity(n)
    return S, inverse


@cache
def trees(n):
    if n==1:
        return ((),)
    pool=[(i,t) for i in range(1,n) for t in trees(i)]
    def take(rem,start=0):
        if rem==0:
            yield ()
            return
        for k in range(start,len(pool)):
            d,t=pool[k]
            if d>rem:
                break
            for tail in take(rem-d,k):
                yield (t,)+tail
    return tuple(take(n-1))


@cache
def tree_data(t):
    children=[tree_data(u) for u in t]
    n=1+sum(k for k,f in children)
    return n,n*prod(f for k,f in children)


def stages(A):
    @cache
    def weight(t):
        columns=[act(A,weight(u)) for u in t]
        return [prod(c[i] for c in columns) for i in range(len(A))]
    return weight


def basis(vectors):
    pivots={}
    for row in vectors:
        v=list(map(F,row))
        for i,p in sorted(pivots.items()):
            a=v[i]
            if a:
                v=[x-a*y for x,y in zip(v,p,strict=True)]
        j=next((k for k,a in enumerate(v) if a),None)
        if j is not None:
            pivots[j]=[a/v[j] for a in v]
    return list(pivots.values())


def check_band(A,i,j,d):
    n=len(A)
    S,J=shear(n,i,j,F(2))
    B=mul(mul(S,A),J)
    assert mul(B,S)==mul(S,A)
    f,g=stages(A),stages(B)
    assert all(f(t)[i]==f(t)[j] for k in range(d) for t in trees(k+1))
    assert any(f(t)[i]!=f(t)[j] for t in trees(d+1))
    W=[basis(f(t) for t in trees(k+1)) for k in range(3*d)]
    D=[basis(sub(g(t),act(S,f(t))) for t in trees(k+1)) for k in range(3*d)]
    assert all(not D[k] for k in range(2*d))
    for k in range(2*d,3*d):
        direct=[cov(S,x,y) for a in range(d,k-d+1) for x in W[a] for y in W[k-a]]
        products=[had(x,act(S,y)) for a in range(2*d,k) for x in D[a] for y in W[k-a]]
        predicted=basis([act(B,x) for x in D[k-1]]+direct+products)
        assert len(predicted)==len(D[k])==len(basis(predicted+D[k]))


def main():
    if not __debug__:
        raise RuntimeError("Use assertions; do not run with -O.")
    random=Random(18427)
    for q in (2,3,4,5,6,8,9,12):
        for _ in range(45):
            s=[random.randrange(q) for _ in range(4)]
            s.append((1-sum(s))%q)
            u,v=[[random.randrange(q) for _ in range(5)] for _ in range(2)]
            difference=dot(s,u)*dot(s,v)-dot(s,had(u,v))
            pair_formula=-sum(s[j]*s[k]*(u[j]-u[k])*(v[j]-v[k])
                              for j in range(5) for k in range(j+1,5))
            assert (difference-pair_formula)%q==0
    print("360 exact row formulas over eight finite rings.")

    count=0
    for _ in range(48):
        A=[[F(random.randrange(-2,3),2) if j<i else F(0)
           for j in range(5)] for i in range(5)]
        A[4][0]+=sum(A[3])-sum(A[4])
        f=stages(A)
        if f((((),),))[3]!=f((((),),))[4]:
            check_band(A,3,4,2)
            count+=1
    assert count==44
    check_band([[F(i==j+1) for j in range(4)] for i in range(4)],2,3,3)
    print(f"Exact span equality by enumeration in {count} d=2 cases and one d=3 case.")

    A=[[F(0)]*4,[F(1,2),F(0),F(0),F(0)],
       [F(0),F(1,2),F(0),F(0)],[F(0),F(0),F(1),F(0)]]
    b=list(map(F,["1/6","1/3","1/3","1/6"]))
    S,J=shear(4,1,2,F(2))
    B,bp=mul(mul(S,A),J),mul([b],J)[0]
    f,g=stages(A),stages(B)
    assert len([t for n in range(1,5) for t in trees(n)])==8
    for n in range(1,5):
        for t in trees(n):
            assert dot(b,f(t))==dot(bp,g(t))==F(1,tree_data(t)[1])
    fork=(((),),((),))
    assert tree_data(fork)==(5,20)
    assert dot(b,f(fork))==F(1,16) and dot(bp,g(fork))==F(1,12)
    print("Classical RK4 gauge: eight paid trees, fork weight 1/16 -> 1/12.")

    for d in range(2,10):
        n=d+1
        A=[[F(i==j+1) for j in range(n)] for i in range(n)]
        S,J=shear(n,d-1,d,F(2))
        B=mul(mul(S,A),J)
        f,g=stages(A),stages(B)
        child=()
        for _ in range(d-1):
            child=(child,)
        fork=(child,child)
        assert tree_data(fork)[0]==2*d+1
        b=[F(j==d) for j in range(n)]
        assert dot(b,f(fork))==1 and dot(mul([b],J)[0],g(fork))==2
    print("Sharp equal-clock chain at first fork for d=2,...,9.")

    A=[[F(0),F(0)],[F(1),F(0)]]
    S,J=shear(2,0,1,F(-1))
    B=mul(mul(S,A),J)
    f,g=stages(A),stages(B)
    assert not basis(sub(g(t),act(S,f(t))) for t in trees(4))
    c=f(((),))
    cp=g(((),))
    square=had(c,c)
    error=sub(had(cp,cp),act(S,square))
    assert error==[0,2]
    assert cov(S,c,square)==[0,2]
    assert had(error,cp)==[0,-2]
    print("Sharp band limit d=1: grade-three covariance and transport cancel, while independent generators would not.")

    z=[[F(0)]]
    assert mul(z,[[F(2)]])==mul([[F(2)]],z)
    assert sub(stages(z)(()),act([[F(2)]],stages(z)(())))==[-1]
    assert cov(identity(2),[0,1],[0,1])==[0,0]
    assert sub(stages(A)(((),)),stages([[F(0)]*2]*2)(((),)))==[0,1]
    print("Dropping unitality or extension intertwining fails in the first eligible grade.")


if __name__=="__main__":
    main()
