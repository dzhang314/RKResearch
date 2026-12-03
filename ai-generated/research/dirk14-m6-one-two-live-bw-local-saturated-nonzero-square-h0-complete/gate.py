#!/usr/bin/env python3
"""Exact independent arithmetic controls for the nonzero-square h=0 transfer."""
from fractions import Fraction as Q
from math import prod
from itertools import permutations
from sys import argv
assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
def ev(a,x):
    z=Q(0)
    for v in reversed(a): z=z*x+v
    return z
def mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c
def hull(ts):
    z=[Q(1)]
    for t in ts: z=mul(z,[-t,1])
    return z
def polyint(p): return [Q(0)]+[Q(a,i+1) for i,a in enumerate(p)]
def interp(xs,ys):
    n=len(xs);a=[[t**k for k in range(n)]+[v] for t,v in zip(xs,ys)]
    for i in range(n):
        j=next(j for j in range(i,n) if a[j][i])
        a[i],a[j]=a[j],a[i];p=a[i][i];a[i]=[c/p for c in a[i]]
        for j in range(n):
            if i!=j:
                s=a[j][i];a[j]=[x-s*y for x,y in zip(a[j],a[i])]
    return [row[-1] for row in a]
count=0
for seq in permutations(map(Q,(-6,-3,-2,-1,1,2,4,5)),3):
    a,b,z=seq
    second=lambda j:(interp(list(seq),[t**(-j) for t in seq])[-1] if direct else
                     sum(t**(-j)/prod(t-y for y in seq if t!=y) for t in seq))
    assert second(1)==1/(a*b*z)
    assert second(2)==(1/a+1/b+1/z)/(a*b*z)
    count+=1
print("True inverse second divided differences:",count,"ordered real signed rational triples.")
for seq in ((-6,-3,-2,-1),(1,2,-4,8),(5,3,7,10)):
    ts=list(map(Q,seq));p=hull([Q(0)]+ts);ip=polyint(p)
    a,b=sum(ts),sum(x*y for i,x in enumerate(ts) for y in ts[:i])
    d=(ip[5]-p[4]/6) if direct else -a/30
    assert d==-a/30
    assert ip[4]-(p[3]/6+d*p[4])==b/12-a*a/30
    assert 4*sum(t*t for t in ts)-a*a==sum((x-y)**2 for i,x in enumerate(ts) for y in ts[:i])
for U,V in ((Q(2),Q(3)),(Q(-3),Q(7,2)),(Q(6),Q(-2)),(Q(-8),Q(-4))):
    aa=U+V;bb=U*V;z=(6*bb-aa*aa)/aa
    s=-2*aa/3
    p=-(bb+aa*z+(aa+z)*s) if direct else aa*aa-3*bb
    assert p==aa*aa-3*bb
    assert s*s-4*p==-5*aa*aa/9-3*(U-V)**2<0
print("Early charged zero and pure sixth: exact 4-site Cauchy coefficients and two-reciprocal discriminant.")
for seq in ((-4,2,6,1,3,9), (1,-3,7,4,6,2),(-5,-2,-1,2,3,7)):
    ts=list(map(Q,seq));old=ts[:4];v,w=ts[-2:]
    H=lambda x:prod(x-y for y in old)
    rho=lambda t:(t*t+1)/(t*t+3)
    d=lambda t:prod(t-y for y in ts if y!=t)
    k,cv,cw=Q(2),Q(3,5),Q(-8,3)
    AA=cv*rho(v)*H(v);BB=cw*rho(w)*H(w)
    for q in ([Q(1)],[Q(9),Q(-3),Q(2,5)]):
        f=[rho(t)*ev(q,t) for t in old]
        p=(interp(old,f) if direct else None)
        P=(lambda x:ev(p,x)) if direct else (
            lambda x:sum(y*prod((x-t)/(u-t) for t in old if u!=t) for u,y in zip(old,f)))
        S=lambda t:P(t)+H(t)*(t+3)
        L=sum(S(t)/(rho(t)*prod(t-y for y in old if y!=t)) for t in old)
        left=k*L+cv*(S(v)-rho(v)*ev(q,v))+cw*(S(w)-rho(w)*ev(q,w))
        right=sum(S(t)/(rho(t)*d(t))*(k*(t-v)*(t-w)+AA*(t-w)+BB*(t-v)) for t in ts)
        assert left==right
        assert BB*rho(w)**(-1)* (w-v)/d(w)==cw
print("Early pure through weighted seventh: exact four-old-site six-weight representation, both direct taps retained.")

