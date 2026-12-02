"""Exact QQ third-mark alias reduction on the five fixed grids."""
from fractions import Fraction as F
from math import comb


def trim(f):
    f = list(f)
    while f and f[-1] == 0:
        f.pop()
    return tuple(f)


def mul(f, g):
    if not f or not g:
        return ()
    h = [F(0)]*(len(f)+len(g)-1)
    for i, u in enumerate(f):
        for j, v in enumerate(g):
            h[i+j] += u*v
    return trim(h)


def sub(f, g):
    h = [F(0)]*max(len(f), len(g))
    for i, u in enumerate(f):
        h[i] += u
    for i, v in enumerate(g):
        h[i] -= v
    return trim(h)


def rem(f, d):
    f = trim(f)
    while len(f) >= len(d):
        f = sub(f, mul((F(0),)*(len(f)-len(d))+(f[-1]/d[-1],), d))
    return f


def integral(f):
    return (F(0),)+tuple(c/(i+1) for i, c in enumerate(f))


for q in range(6, 11):
    n=q-1
    d=tuple(F(k*(-1)**(q-k)*comb(q,k)*comb(q+k,k),q*(q+1))
            for k in range(1,q+1))
    p=(F(0),)+d
    u=(F(0),F(0))+tuple(i*c for i,c in enumerate(d) if i)
    b=F(q+1,2*q)
    x1=(F(-1),F(1))
    xb=(-b,F(1))
    v=mul(x1,xb)
    inp=(F(0),)+rem(mul(u,v)[1:],d)
    jp=integral(p)
    j=integral(inp)
    base=rem(mul(x1,u),d)
    assert base
    assert rem(sub(jp,mul((F(1,q*(q+1)),),mul(x1,u))),d)==()
    cube=mul((F(-1,n-1),),mul(x1,mul(xb,xb)))
    diff=rem(sub(j,mul(u,cube)),d)
    i=next(i for i,c in enumerate(base) if c)
    coefficient=(diff[i] if i<len(diff) else F(0))/base[i]
    assert sub(diff,mul((coefficient,),base))==()
    print("order",2*q,"marked root",b,"cubic lead",cube[-1],"free alias coefficient",coefficient)
