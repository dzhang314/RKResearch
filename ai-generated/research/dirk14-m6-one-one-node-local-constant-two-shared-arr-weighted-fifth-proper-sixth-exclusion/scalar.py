#!/usr/bin/env python3
"""True ARR early-root tests: full degree and gcd via FLINT."""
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
    G=-X*(1+X)
    K=(X+1)**2*(2*X-1)*(5*X*X-14*X+5)
    C=(X-1)*(X-2)
    assert X*H-G==X*C and H**4+K==C*(X-1)**2*(X**4-11*X**3+36*X**2-8*X-2)
    def homog(f):return sum((int(f[i])*G**i*H**(3-i) for i in range(4)),Z)
    n=0
    for b,s in permutations(grid,2):
        missing=tuple(t for t in grid if t not in (b,s))
        A=O
        for t in missing:A*=X-t
        for r in (b,s):
            v=(1-r)%p
            e,rm=divmod(d,X-v);assert rm.is_zero()
            J=I(X*e*inv(v*int(dp(v))))
            vals=[mk[t]*inv(J(1-t))%p for t in missing]
            Q0=fit(missing,vals)
            Q1=fit(missing,[t*q%p for t,q in zip(missing,vals)])
            q0,q1=Q0.compose(b*X),Q1.compose(b*X)
            assert Q1==X*Q0-int(Q0[3])*A
            f,ef=divmod(H*homog(q0)+K*q0,C)
            g,eg=divmod(q1*homog(q0)-q0*homog(q1),X*C)
            assert ef.is_zero() and eg.is_zero()
            assert Q0.degree()==3
            assert f.degree()==g.degree()==6 and f.gcd(g).degree()==0,(p,b,s,r)
            n+=1
    assert n==60
    print(p,"60 actual ARR proper-sixth targets; full (6,6), no common r")
