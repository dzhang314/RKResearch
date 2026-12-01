#!/usr/bin/env python3
"""True RRA two earliest regular polynomial gates via FLINT."""
from itertools import permutations
from math import isqrt
from flint import nmod_poly

D=(1,-27,225,-825,1485,-1287,429)
for p in (1237,202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    P=lambda a=():nmod_poly(list(a),p)
    X,O,Z=P((0,1)),P((1,)),P()
    inv=lambda x:pow(int(x)%p,-1,p)
    I=lambda f:P([0]+[int(v)*inv(i+1)%p for i,v in enumerate(f.coeffs())])
    d=P(D);dp=d.derivative()
    grid=tuple(t for t in range(p) if int(d(t))==0)
    assert len(grid)==6 and 0 not in grid and 1 not in grid and {(1-t)%p for t in grid}==set(grid)
    dd=429*O
    mk={}
    for t in grid:
        dd*=X-t
        q,e=divmod(d,X-t);assert e.is_zero() and int(dp(t))
        c=int(I(X*(X-1)*q)(1));assert c
        mk[t]=t*(t-1)*inv(c)%p
    assert dd==d
    def fit(S,vs):
        f=Z
        for t,y in zip(S,vs):
            q=O
            for v in S:
                if v!=t:q*=(X-v)*inv(t-v)
            f+=y*q
        assert [int(f(v)) for v in S]==vs
        return f
    H=1+X*X-4*X
    GG=-(X+1)
    G=X*GG
    def homog(f,A,B):return sum((int(f[i])*A**i*B**(3-i) for i in range(4)),Z)
    C=(X-1)*H*(X+1)
    n=0
    for z,s in permutations(grid,2):
        missing=tuple(t for t in grid if t not in (z,s))
        W=O
        for t in missing:W*=X-t
        for u in (z,s):
            v=(1-u)%p
            e,rm=divmod(d,X-v);assert rm.is_zero()
            J=I(X*e*inv(v*int(dp(v))))
            vals=[mk[t]*inv(J(1-t))%p for t in missing]
            Q0=fit(missing,vals)
            Q1=fit(missing,[t*q%p for t,q in zip(missing,vals)])
            assert Q1==X*Q0-int(Q0[3])*W
            A=z*H
            a0,b0=homog(Q0,A,G),homog(Q0,A,GG)
            a1,b1=homog(Q1,A,G),homog(Q1,A,GG)
            f,ef=divmod((2*X-1)*b0-(2-X)*a0,X-1)
            g,eg=divmod(a1*b0-a0*b1,C)
            assert ef.is_zero() and eg.is_zero()
            assert f.degree()==6 and g.degree()==8 and f.gcd(g).degree()==0 and Q0.degree()==3
            n+=1
    assert n==60
    print(p,"60 actual RRA proper-sixth targets; full (6,8), no common r")
