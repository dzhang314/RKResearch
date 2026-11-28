"""Small exact coefficient-field arithmetic for verified guard gcds."""
from flint import fmpq_poly
from itertools import zip_longest
class ZeroDivisor(Exception):
    pass
def trim(a):
    while a and not a[-1]:a.pop()
    return a
class CoefField:
    def __init__(self,f):
        self.f=f/f.leading_coefficient()
        self.z=fmpq_poly()
        self.o=fmpq_poly([1])
    def lift(self,a):return fmpq_poly(a)%self.f
    def add(self,a,b):return (a+b)%self.f
    def sub(self,a,b):return (a-b)%self.f
    def mul(self,a,b):return (a*b)%self.f
    def inv(self,a):
        g,u,v=a.xgcd(self.f)
        assert g.degree()==0
        return u/g[0]
def psub(a,b,B):return trim([B.sub(x,y) for x,y in zip_longest(a,b,fillvalue=B.z)])
def pmul(a,b,B):
    if not a or not b:return []
    p=[B.z]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):p[i+j]=B.add(p[i+j],B.mul(x,y))
    return trim(p)
def pscale(a,x,B):return trim([B.mul(t,x) for t in a])
def pdiv(A,C,B):
    assert C
    a=A.copy();d=len(C)-1;b=B.inv(C[-1]);Q=[B.z]*max(0,len(A)-d)
    while len(a)>d:
        k=len(a)-1-d;c=B.mul(a[-1],b);Q[k]=c
        for i,x in enumerate(C):a[i+k]=B.sub(a[i+k],B.mul(c,x))
        trim(a)
    return trim(Q),a
def pgcd(A,C,B):
    while C:A,C=C,pdiv(A,C,B)[1]
    return pscale(A,B.inv(A[-1]),B) if A else []
def uc(P,B):
    dd=P.to_dict();Y=[[] for _ in range(int(P.degrees()[1])+1)]
    for (i,k),c in dd.items():
        L=Y[k]
        if len(L)<=i:L.extend([0]*(i+1-len(L)))
        L[i]=c
    return trim([B.lift(L) for L in Y])
