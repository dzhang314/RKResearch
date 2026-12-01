#!/usr/bin/env python3
"""Exact marked proper quintic first-three repeat and zero-gap contacts."""
from math import isqrt
import sys

D=[1,-27,225,-825,1485,-1287,429]
P=(1237,1361,202751,202987)
arg=sys.argv[1] if len(sys.argv)>1 else "stdlib"
assert arg in ("stdlib","both") and len(sys.argv)<=2

class Pol:
    def __init__(self,c,p):
        if isinstance(c,int): c=[c]
        self.c=[x%p for x in c]; self.p=p
        while self.c and self.c[-1]==0: self.c.pop()
    def coerc(self,z):
        if isinstance(z,Pol):
            assert z.p==self.p
            return z
        return Pol(z,self.p)
    def __add__(self,z):
        z=self.coerc(z); out=[0]*max(len(self.c),len(z.c))
        for i,a in enumerate(self.c):out[i]+=a
        for i,a in enumerate(z.c):out[i]+=a
        return Pol(out,self.p)
    __radd__=__add__
    def __neg__(self):return Pol([-a for a in self.c],self.p)
    def __sub__(self,z):return self+(-self.coerc(z))
    def __rsub__(self,z):return (-self)+z
    def __mul__(self,z):
        z=self.coerc(z)
        if not self.c or not z.c:return Pol([],self.p)
        out=[0]*(len(self.c)+len(z.c)-1)
        for i,a in enumerate(self.c):
            for j,b in enumerate(z.c):out[i+j]+=a*b
        return Pol(out,self.p)
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        out=Pol(1,self.p)
        for _ in range(n):out=out*self
        return out
    def __call__(self,x):
        out=0
        for a in reversed(self.c):out=(out*x+a)%self.p
        return out
    def __divmod__(self,z):
        z=self.coerc(z)
        assert z.c
        out=[0]*max(0,len(self.c)-len(z.c)+1)
        q=self
        inv=pow(z.c[-1],-1,self.p)
        while len(q.c)>=len(z.c):
            i=len(q.c)-len(z.c)
            out[i]=q.c[-1]*inv%self.p
            q=q-Pol([0]*i+[out[i]],self.p)*z
        return Pol(out,self.p),q
    def gcd(self,z):
        u,v=self,z
        while v.c:
            _,r=divmod(u,v)
            u,v=v,r
        return u*pow(u.c[-1],-1,u.p)
    def deg(self):return len(self.c)-1

def det_of_padded(f,g,d,e,p):
    # Use independent padded degrees f:d,g:e. Only f needs maximum/full
    # degree to reject a root at infinity, even if g drops at this reduction.
    h=f.c+[0]*(d+1-len(f.c));k=g.c+[0]*(e+1-len(g.c))
    M=[[0]*(d+e) for _ in range(d+e)]
    for j in range(e):M[j][j:j+d+1]=h[::-1]
    for j in range(d):M[e+j][j:j+e+1]=k[::-1]
    sign=1
    for j in range(d+e):
        i=next((k for k in range(j,d+e) if M[k][j]),None)
        if i is None:return 0
        if i!=j:M[i],M[j]=M[j],M[i];sign=-sign
        v=M[j][j];sign=sign*v%p
        for i in range(j+1,d+e):
            w=M[i][j]*pow(v,-1,p)%p
            if w:M[i]=[(a-w*b)%p for a,b in zip(M[i],M[j])]
    return sign%p

from flint import fmpz_mpoly_ctx
C0=fmpz_mpoly_ctx.get(("theta","ratio")); th,X=C0.gens()
pp=[C0.constant(0)]*6;pp[-1]=C0.constant(429)
for i in range(4,-1,-1):pp[i]=D[i+1]+th*pp[i+1]
h=1+X*X-4*X;g=-X*(1+X);d=(h,X*h,g)
A=X**3*(2-X);W=3*g**4-4*(1+X)*g**3*h+6*X*g*g*h*h
s1=(1+X)*(h-X);s2=-6*X*X*h;s3=-X*X*(1+X)*h*h
Ms=(5*X**3-6*X*X+4*X-1,X**3-4*X*X+6*X-5,(X*X-3*X+1)*(5*X*X-14*X+5))
factors=[3*h*h,-3*X*X*h*h,3*X*X*(X+1)]
guards=[X**3*(X-2)**2*(X-1)*h**4,X**3*(X-1)*(2*X-1)**2*h**4,X**3*(X-1)]
for i,den in enumerate(d):
 e=[sum(pp[j]*(th*b)**j*den**(5-j) for j in range(6)) for b in d]
 G=(W*e[1]-A*h**4*e[2],(2*X-1)*h**4*e[2]-W*e[0],(2*X-1)*e[1]-A*e[0])[i]
 Gi,E=divmod(G,guards[i]);assert E.is_zero() and Gi.degrees()[1]==(10,10,12)[i]
 M=12*den**3-15*s1*den**2+20*s2*den-30*s3
 assert (M-factors[i]*Ms[i]).is_zero()
print("integer exact marked ratio degrees 10,10,12; three anchored-primitive factorizations")

for p in P:
    assert p>7 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    d=Pol(D,p);r=Pol([0,1],p)
    roots=[i for i in range(p) if d(i)==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    h=1+r*r-4*r;g=-r*(1+r);xyz=(h,r*h,g)
    W=3*g**4-4*(1+r)*g**3*h+6*r*g*g*h*h; A=r**3*(2-r)
    M=(5*r**3-6*r*r+4*r-1,r**3-4*r*r+6*r-5,(r*r-3*r+1)*(5*r*r-14*r+5))
    guards=[r**3*(r-2)**2*(r-1)*h**4,r**3*(r-1)*(2*r-1)**2*h**4,r**3*(r-1)]
    gap=3*r*r-7*r+3
    if arg=="both":
        from flint import fmpz_mod_poly_ctx
        C=fmpz_mod_poly_ctx(p)
    vals=[1]*6
    for th in roots:
        P0,er=divmod(d,r-th);assert not er.c
        for i,den in enumerate(xyz):
            E=[sum(c*(th*A0)**j*den**(5-j) for j,c in enumerate(P0.c)) for A0 in xyz]
            G=(W*E[1]-A*h**4*E[2],(2*r-1)*h**4*E[2]-W*E[0],(2*r-1)*E[1]-A*E[0])[i]
            Z,err=divmod(G,guards[i]);assert not err.c and Z.deg()==(10,10,12)[i]
            for j,other in enumerate((M[i],gap)):
                assert Z.gcd(other).c==[1]
                if arg=="both":
                    assert C(Z.c).gcd(C(other.c)).is_one()
                vd=det_of_padded(Z,other,(10,10,12)[i],other.deg(),p)
                assert vd
                vals[2*i+j]=vals[2*i+j]*vd%p
    print(p,"18 fixed marked profiles: repetition and zero-gap determinants",vals)
