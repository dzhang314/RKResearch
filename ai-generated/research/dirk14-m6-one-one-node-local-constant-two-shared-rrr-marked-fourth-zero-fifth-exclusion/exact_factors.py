#!/usr/bin/env python3
"""True three-regular scale coefficients and exact two resultant factors."""
from ast import literal_eval
from fractions import Fraction as F
from pathlib import Path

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
def divisors(a,b):
    if a.is_zero():return 999
    n=0
    while True:
        q,e=divmod(a,b)
        if e:return n
        a=q;n+=1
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
T=r*r-r+1
kv=[(r-2)*(r-1)**2*(2*r-1)*(r*r+8*r+1),
    3*r*(r-1)**2*(r+1)*T,2*r*r*(r+1)**2*T,3*r**3*(r+1)**3,12*r**4*(r+1)**2]
assert max(c.degree() for c in kv)==6
assert 3*G**4-4*(1+r)*G**3*H+6*r*G**2*H**2==r**3*(r-2)*(r+1)**2*(2*r-1)*M
assert G-H==-(r-1)*(2*r-1) and G-r*H==-r*(r-1)*(r-2)
for j,c in enumerate(kv):
    raw=G**j*H**(5-j)-(2*r-1)**2*r**j*(r+1)**2*M-r**4*(r-2)**2*(r+1)**2*M
    assert raw==-c*(r-2)*(r-1)**2*(2*r-1)
B=kv[::-1]
for fac,av,bv,k in (
        (r,[4,3,2,1,1,0],[4,3,2,1,0],16),
        (r+1,[2,1,0,1,0,1],[2,3,2,1,0],4)):
    assert all(divisors(c,fac)>=v for c,v in zip(A,av))
    assert all(divisors(c,fac)>=v for c,v in zip(B,bv))
    assert tropical(av,bv)==k
print("exact three-regular quartic coefficients and r^16(r+1)^4 padded determinant factors verified over Q[r]")
