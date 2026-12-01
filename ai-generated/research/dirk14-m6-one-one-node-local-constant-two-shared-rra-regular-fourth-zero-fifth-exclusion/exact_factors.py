#!/usr/bin/env python3
"""Characteristic-zero coefficient degree/factor certificate, stdlib only."""
from ast import literal_eval
from fractions import Fraction as F
from pathlib import Path
from regular_build import build

class Q(tuple):
    def __new__(cls,a=()):
        if isinstance(a,(int,F)):a=(a,)
        a=list(map(F,a))
        while a and not a[-1]:a.pop()
        return tuple.__new__(cls,a)
    def at(self,i):return self[i] if i<len(self) else F(0)
    def degree(self):return len(self)-1
    def is_zero(self):return len(self)==0
    def __add__(a,b):
        b=Q(b);return Q(a.at(i)+b.at(i) for i in range(max(len(a),len(b))))
    __radd__=__add__
    def __neg__(a):return Q(-q for q in a)
    def __sub__(a,b):return a+-Q(b)
    def __rsub__(a,b):return Q(b)+-a
    def __mul__(a,b):
        b=Q(b)
        if not a or not b:return Q()
        a1=[F(0)]*(len(a)+len(b)-1)
        for j,x in enumerate(a):
            for k,y in enumerate(b):a1[j+k]+=x*y
        return Q(a1)
    __rmul__=__mul__
    def __pow__(a,k):
        assert k>=0
        q=Q(1)
        for _ in range(k):q=q*a
        return q
    def __divmod__(a,b):
        b=Q(b);assert b
        q=[F(0)]*max(0,len(a)-len(b)+1)
        while a and len(a)>=len(b):
            j=len(a)-len(b);c=a[-1]/b[-1]
            q[j]=c
            a=a-Q((0,)*j+(c,))*b
        return Q(q),a
    def __mod__(a,b):return divmod(a,b)[1]

def gcd(a,b):
    while b:a,b=b,a%b
    return a*F(1,a[-1]) if a else a

r=Q((0,1));H=r*r-4*r+1;G=-r*(r+1);M=5*r*r-14*r+5
zero,one=Q(),Q(1)
def inv(n):return F(1,n)
def at(a,i):return a[i] if i<len(a) else zero
def pad(a,n):return a+[zero]*(n-len(a))
def divisors(a,b):
    if a.is_zero():return 999
    n=0
    while True:
        q,e=divmod(a,b)
        if e:return n
        a=q;n+=1
def homog(co,n):
    return sum((x*G**j*H**(n-j) for j,x in enumerate(co)),zero)
def tropical(v,u):
    # Row-wise minimum of valuations of every permitted permutation term.
    t=[[999]*j+v+[999]*(len(u)-2-j) for j in range(len(u)-1)]
    t+=[[999]*j+u+[999]*(len(v)-2-j) for j in range(len(v)-1)]
    d={0:0}
    for row in t:
        e={}
        for mask,value in d.items():
            for k,w in enumerate(row):
                if ((mask>>k)&1)==0:
                    new=mask|(1<<k);e[new]=min(e.get(new,999),value+w)
        d=e
    assert len(d)==1
    return next(iter(d.values()))

A=list(map(Q,literal_eval(Path(__file__).with_name("coefficients.txt").read_text())))
assert len(A)==6 and max(x.degree() for x in A)==12
# B is homogeneous quadratic in the five possibly non-monic input
# coefficients. The square terms and remaining ten mixed terms suffice.
vs=[tuple(int(j==i) for j in range(5)) for i in range(5)]
squares=[pad(build(Q,inv,z)[0],7) for z in vs]
quad=squares[:]
for i in range(5):
    for j in range(i+1,5):
        w=[a+b for a,b in zip(vs[i],vs[j])]
        b=pad(build(Q,inv,w)[0],7)
        quad.append([a-c-d for a,c,d in zip(b,squares[i],squares[j])])
assert len(quad)==15
assert max(c.degree() for b in quad for c in b)==18
tv=((r,[4,3,2,1,1,0],[6,5,4,3,2,1,0],24),
    (r+1,[2,1,0,1,0,1],[8,5,4,3,0,1,0],8),
    (r-2,[1,0,0,0,0,0],[1,0,0,0,0,0,0],1),
    (2*r-1,[1,0,0,0,0,0],[1,0,0,0,0,0,0],1))
for factor,a,b,w in tv:
    assert all(divisors(x,factor)>=v for x,v in zip(A,a))
    assert all(divisors(x,factor)>=v for B in quad for x,v in zip(B,b))
    assert tropical(a,b)==w
J=r*r-3*r+1
assert gcd(J,r*(r-1)*(r+1)*(r-2)*(2*r-1)*H*M)==one
assert not homog(A,5)%J
assert all(not homog(b,6)%J for b in quad)
print("exact Q[r] dynamic RRA E4 degree, four valuation factors, and common marked-root J fibre verified")
