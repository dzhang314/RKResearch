#!/usr/bin/env python3
"""Genuine RRR three-root quintic and true primitive minors, via FLINT."""
from itertools import permutations
from math import isqrt
from hashlib import sha256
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
    n=0
    dig=sha256()
    for u,s in permutations(grid,2):
        missing=tuple(t for t in grid if t not in (u,s))
        W=O
        for t in missing:W*=X-t
        v=(1-u)%p
        e,rm=divmod(d,X-v);assert rm.is_zero()
        J=I(X*e*inv(v*int(dp(v))))
        vals=[mk[t]*inv(J(1-t))%p for t in missing]
        Q0=fit(missing,vals)
        Q1=fit(missing,[t*q%p for t,q in zip(missing,vals)])
        lam=int(Q0[3]); assert lam and Q1==X*Q0-lam*W
        bs=[int(Q1[i])-int(Q0[i])*X for i in range(4)]
        t=-bs[0];v=bs[1];w=-bs[2];l=bs[3]
        P0=w*v-6*t*l
        gate=v**3*(P0-t*l)-6*t*P0**2
        rr=[3*v*P0*w*t-24*t**2*P0*l,
            3*v*P0*(l*t-w*v)+24*t*P0*l*v,
            3*v*P0*(w*w-l*v)-24*t*P0*l*w+6*t*v*v*l*l]
        pr=[l*int(Q0[0])+lam*t,l*int(Q0[1])-lam*v,l*int(Q0[2])+lam*w]
        minors=[rr[i]*pr[j]-rr[j]*pr[i] for i,j in ((0,1),(0,2),(1,2))]
        assert gate.degree()==5
        assert all(a.degree()==5 and a.gcd(gate).degree()==0 for a in minors)
        dig.update((repr((u,s,tuple(map(int,gate)),tuple(tuple(map(int,a)) for a in minors)))+"\n").encode())
        n+=1
    assert n==30
    print(p,"30 actual RRR target pairs: full (5,5), all three minors independently coprime",dig.hexdigest())
