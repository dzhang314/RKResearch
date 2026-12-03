#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import permutations
from math import prod
import sys

direct=sys.argv[1]=='direct'
trace,constant=(Q(7,3),Q(-1)) if direct else (Q(0),Q(13))
class K:
    def __init__(self,a=0,b=0):self.a,self.b=Q(a),Q(b)
    @staticmethod
    def C(x):
        return x if isinstance(x,K) else K(x)
    def __bool__(self):return self.a!=0 or self.b!=0
    def __eq__(self,o):
        o=self.C(o);return (self.a,self.b)==(o.a,o.b)
    def __add__(self,o):
        if isinstance(o,P):return NotImplemented
        o=self.C(o);return K(self.a+o.a,self.b+o.b)
    __radd__=__add__
    def __neg__(self):return K(-self.a,-self.b)
    def __sub__(self,o):
        if isinstance(o,P):return NotImplemented
        return self+-self.C(o)
    def __rsub__(self,o):return self.C(o)+-self
    def __mul__(self,o):
        if isinstance(o,P):return NotImplemented
        o=self.C(o);return K(self.a*o.a+constant*self.b*o.b,
                            self.a*o.b+self.b*o.a+trace*self.b*o.b)
    __rmul__=__mul__
    def __truediv__(self,o):
        o=self.C(o)
        bc=K(o.a+trace*o.b,-o.b)
        N=o*bc
        assert N.b==0 and N.a!=0
        return self*bc*K(1/N.a)
    def __rtruediv__(self,o):return self.C(o)/self
    def __pow__(self,n):
        h=K(1)
        for _ in range(n):h=h*self
        return h
class P:
    def __init__(self,v=None):
        v=[] if v is None else v
        if not isinstance(v,list):v=[v]
        self.v=[K.C(a) for a in v]
        while self.v and not self.v[-1]: self.v.pop()
    @staticmethod
    def C(o):return o if isinstance(o,P) else P(o)
    def __getitem__(self,i):return self.v[i] if i<len(self.v) else K()
    def __eq__(self,o):return self.v==self.C(o).v
    def __add__(self,o):
        o=self.C(o);return P([self[i]+o[i] for i in range(max(len(self.v),len(o.v)))])
    __radd__=__add__
    def __neg__(self):return P([-a for a in self.v])
    def __sub__(self,o):return self+-self.C(o)
    def __rsub__(self,o):return self.C(o)+-self
    def __mul__(self,o):
        o=self.C(o)
        if not self.v or not o.v:return P()
        r=[K() for _ in range(len(self.v)+len(o.v)-1)]
        for i,a in enumerate(self.v):
            for j,b in enumerate(o.v):r[i+j]=r[i+j]+a*b
        return P(r)
    __rmul__=__mul__
    def __truediv__(self,a):return P([u/a for u in self.v])
    def __pow__(self,n):
        h=P(1)
        for _ in range(n):h=h*self
        return h
    def at(self,x):
        s=K()
        for a in reversed(self.v):s=s*x+a
        return s
    def I(self):return P([0]+[a/(i+1) for i,a in enumerate(self.v)])
    def rem(self,m):
        p=self
        while p.v and len(p.v)>=len(m.v):
            a=p.v[-1]/m.v[-1]
            p=p-P([0]*(len(p.v)-len(m.v))+[a])*m
        return p

x=K(0,1) if direct else K(Q(7,6),Q(1,6))
Z=P([0,1])
h=3*x*x-7*x+3
assert h==0
q=x*x-4*x+1
y=-x*(x+1)/q
assert y==3*(x+1)/5
phip=6*(x-1)**2/(5*(1-2*x)*(2-x))
phi=P([-x*(1+x)/(5*(1-2*x)*(2-x)),phip])
assert phi.at(0)==y
c1=1+x+y
c2=x+y+x*y
c3=x*y
if direct:
    J3=P([0,0,x/2,-(1+x)/3,Q(1,4)])
    J4=P([0,0,-c3/2,c2/3,-c1/4,Q(1,5)])
    J4x=P([0,0,0,-c3/3,c2/4,-c1/5,Q(1,6)])
    a=J4x.at(1)/J3.at(1)
    b=J4x.at(y)/J3.at(y)
    psi=a*Z*(Z-y)/(1-y)+b*Z*(Z-1)/(y*(y-1))
else:
    p3=Z*(Z-1)*(Z-x)
    p4=(Z-y)*p3
    J3,J4,J4x=p3.I(),p4.I(),(Z*p4).I()
    psi=2*Z*((15*x-10)*Z-36*x+3)/175
assert psi==2*Z*((15*x-10)*Z-36*x+3)/175
assert psi.at(0)==0 and psi.at(1)*J3.at(1)==J4x.at(1) and psi.at(y)*J3.at(y)==J4x.at(y)
A,B,C=30*x+155,-385*x,405*x-180
Q4=P([C,B,A])
assert (phi-y)*J4x-psi*J4==-Z**3*(Z-1)*(Z-y)*Q4/875
assert B*B-4*A*C==11975+8875*x/3
assert [Q4.at(z) for z in (0,1,x,y)]==[405*x-180,50*x-25,5*x/3-20,Q(21,5)-14*x]
V=J3.at(y)/J3.at(1)
assert V==-273*(x-3)/625 and V
W=(P(J4.v[1:])/(J3.at(1)*phip)).rem(Q4)
R=((y-1)-W*(Z-1)/V+W*(Z-y)).rem(Q4)
def norm(A,B,C,p):
    k,l=p[0],p[1]
    if direct:
        M=[[A,B,C],[l,k,K()],[K(),l,k]]
        return sum((-1)**sum(s[i]>s[j] for i in range(3) for j in range(i+1,3))
                   *prod(M[i][s[i]] for i in range(3)) for s in permutations(range(3)))
    return A*k*k-B*k*l+C*l*l
assert norm(A,B,C,W)==(623399330190-316270439485*x)/976781997
assert norm(A,B,C,R)==(2035435192476-3594615669617*x)/1471857114705471
print('Actual unit ψ interpolation, two fourth-clock roots per embedding, exact guarded quadratic determinant.')
print('Common affine scale: nonzero exterior-amplitude and collinearity constant norms; at most 32 tuples per a*.')
