#!/usr/bin/env python3
"""Exact integer Bareiss identity and exact three old-clock singular factors."""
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

from ratio_factors import FACTORS

r=Q((0,1));H=r*r-4*r+1;G=-r*(r+1);M=5*r*r-14*r+5
C=[[Q(a) for a in b] for b in literal_eval(Path(__file__).with_name("primitive_coefficients.txt").read_text())]
S=list(map(Q,FACTORS))
assert S[2]==(r*r-3*r+1)*(7*r*r-22*r+7)
d=Q(34560)*r**7*(r+1)*(r-2)**3*(2*r-1)**3*H*M**3
for s in S:d=d*s
assert d.degree()==44
assert len(C)==2 and all(len(x)==4 for x in C)
bound=3*sum(max(a.degree() for a in x) for x in C)
assert bound==45
def value(p,x):
    v=0
    for a in reversed(p):v=v*x+a
    assert v==int(v)
    return int(v)
def bareiss(M):
    n=len(M);sign=1;prev=1
    for k in range(n-1):
        u=next((j for j in range(k,n) if M[j][k]),None)
        if u is None:return 0
        if u!=k:M[k],M[u]=M[u],M[k];sign=-sign
        c=M[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                v,e=divmod(c*M[i][j]-M[i][k]*M[k][j],prev)
                assert e==0
                M[i][j]=v
            M[i][k]=0
        prev=c
    return sign*M[-1][-1]
for i in range(bound+1):
    rows=[]
    for x in C:
        z=[value(a,i) for a in reversed(x)]
        for j in range(3):rows.append([0]*j+z+[0]*(2-j))
    assert bareiss(rows)==value(d,i)
zero=Q()
for x in C:
    assert not sum(x,zero)%S[0]
    assert not sum((v*r**j for j,v in enumerate(x)),zero)%S[1]
    assert not sum((v*G**j*H**(3-j) for j,v in enumerate(x)),zero)%S[2]
print("exact padded degree-45 resultant identity and all three old-clock factors verified")
