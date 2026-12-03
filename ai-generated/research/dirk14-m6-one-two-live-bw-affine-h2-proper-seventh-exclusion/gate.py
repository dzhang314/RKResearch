#!/usr/bin/env python3
"""Exact independent rows and polynomial arithmetic for the proper seventh."""
from fractions import Fraction as Q
from math import prod
from sys import argv
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
def ev(a,x):
    z=Q(0)
    for v in reversed(a): z=z*x+v
    return z
def add(a,b):
    c=[Q(0)]*max(len(a),len(b))
    for i,x in enumerate(a): c[i]+=x
    for i,x in enumerate(b): c[i]+=x
    return c
def sc(a,k): return [v*k for v in a]
def mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c
def interp(xs,ys):
    n=len(xs);a=[[x**j for j in range(n)]+[y] for x,y in zip(xs,ys)]
    for i in range(n):
        j=next(j for j in range(i,n) if a[j][i])
        a[i],a[j]=a[j],a[i];d=a[i][i];a[i]=[u/d for u in a[i]]
        for j in range(n):
            if j!=i:
                u=a[j][i];a[j]=[p-u*q for p,q in zip(a[j],a[i])]
    return [r[-1] for r in a]
for seq in [(-3,1,2,-7,5,8),(2,3,-1,-2,10,1),(-3,-2,-1,5,4,1)]:
    ts=list(map(Q,seq));n=len(ts)
    if direct:
        rs=[interp(ts,[Q(i==j) for j in range(n)])[-1] for i in range(n)]
    else:
        rs=[1/prod(x-y for y in ts if y!=x) for x in ts]
    ss=[r*t for r,t in zip(rs,ts)]
    for row in (rs,ss):
        assert [sum(a*t**j for a,t in zip(row,ts)) for j in range(4)]==[0]*4
    assert sum(r*t**4 for r,t in zip(rs,ts))==0
    assert sum(s*t**4 for s,t in zip(ss,ts))==sum(r*t**5 for r,t in zip(rs,ts))==1
print("Two independent physical six-node P3 annihilator rows: three exact signed fixtures.")
c=0
for z,v,s,l,A,B in (
    (Q(2),Q(3),Q(5,7),Q(5),Q(2),Q(3)), (Q(-2),Q(3),Q(6,7),Q(1),Q(-3),Q(2)),
    (Q(3),Q(3),Q(-1),Q(-2),Q(2),Q(0)), (Q(1),Q(3),Q(9,2),Q(-1),Q(0),Q(4)),
    (Q(-2),Q(-2),Q(1,2),Q(6),Q(-5),Q(7)) ):
    p=[-A*l,A+B*v];ps=[p[0]+p[1],p[1]]
    def direct_eval(X):
        return z*ev(p,X)*(1-s*(X+1))*(X+1-l)-v*(X+1)*ev(p,X+1)*(1-s*X)
    if direct:
        cubic=interp(list(map(Q,(1,2,7,8))),[direct_eval(x) for x in (1,2,7,8)])
    else:
        cubic=add(sc(mul(mul(p,[1-s,-s]),[1-l,1]),z),
                  sc(mul(mul([1,1],ps),[1,-s]),-v))
    assert ev(cubic,-1)==-z*l*ev(p,-1)
    for X in map(Q,range(2,7)):
        qx=(1-s*X)*(X-l)
        qnext=(1-s*(X+1))*(X+1-l)
        common=(X-l)*ev(p,X)*qnext*z-v*(X+1)*ev(p,X+1)*qx
        assert common==(X-l)*ev(cubic,X)
    # Endgame after P=a(X+1). Use independent coefficient extraction on the
    # quadratic after removing the literal linear factor.
    vals=lambda x:z*(1-s*(x+1))*(x+1-l)-v*(x+2)*(1-s*x)
    if direct:
        q=interp(list(map(Q,(0,1,4))),[vals(x) for x in (0,1,4)])
        assert q[2]==-s*(z-v)
        if z==v: assert q[1]==z*s*l and q[1]!=0
    else:
        q=add(sc(mul([1-s,-s],[1-l,1]),z),sc(mul([2,1],[1,-s]),-v))
        assert q[2]==-s*(z-v)
        if z==v: assert q[1]==z*s*l and q[1]!=0
    c+=1
print("Proper seventh: five exact padded cubic checks, collisions at lambda and at the sixth, and nonzero lambda-sigma coefficient.")

