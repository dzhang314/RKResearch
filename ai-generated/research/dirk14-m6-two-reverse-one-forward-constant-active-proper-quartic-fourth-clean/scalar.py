#!/usr/bin/env python3
"""Exact ordered proper (a,theta) contacts at the third and fourth clean tests."""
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

# Check the cleared three B identities over integers, by matching the
# coefficients of a^3, a^2 theta, a theta^2 and theta^3 separately.
def imul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    while c and c[-1]==0:c.pop()
    return c
def ipow(a,n):
    r=[1]
    for _ in range(n):r=imul(r,a)
    return r
def isc(a,n):return [n*x for x in a]
ip=[0,1]; hp=[1,-4,1]; gp=[0,-1,-1]; rp=[1,1]
sp=[1,-4,-4,1]   # (1+r)(H-r)
s2p=isc(imul([0,0,1],hp),-6)
s3p=imul(imul(ip,ipow(hp,2)),gp)
removed=[ipow(hp,2),imul([0,0,1],ipow(hp,2)),[0,0,1,1]]
redpieces=[
    [isc(hp,2),isc(sp,-3),[0,0,-30],isc(imul([0,0,1],rp),10)],
    [isc(imul(ip,hp),2),isc(sp,-3),[0,-30],isc(rp,10)],
    [isc(imul(ip,ipow(rp,2)),-2),isc(imul(rp,sp),-3),isc(imul(ip,hp),30),isc(ipow(hp,2),10)]]
for den,gauge,red in zip([hp,imul(ip,hp),gp],removed,redpieces):
    source=[isc(ipow(den,3),2),isc(imul(sp,ipow(den,2)),-3),isc(imul(s2p,den),5),isc(s3p,-10)]
    assert [imul(gauge,piece) for piece in red]==source
print("integer exact: three guarded primitive factors")

for p in P:
    assert p>7 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    d=Pol(D,p);r=Pol([0,1],p)
    roots=[i for i in range(p) if d(i)==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    h=1+r*r-4*r
    g=-r*(1+r)
    xyz=[h,r*h,g]
    s1=sum(xyz)
    s2=xyz[0]*xyz[1]+xyz[0]*xyz[2]+xyz[1]*xyz[2]
    s3=xyz[0]*xyz[1]*xyz[2]
    W=3*g**4-4*(1+r)*g**3*h+6*r*g*g*h*h
    ab=r**3*(2-r)
    products=[1]*7
    gap=[1]*3
    fails=[];gapfails=[0]*3
    if arg=="both":
        from flint import fmpz_mod_poly_ctx
        C=fmpz_mod_poly_ctx(p)
    for a in roots:
        for theta in roots:
            if theta==a:continue
            f,z=divmod(d,r-a)
            q,z2=divmod(f,r-theta)
            assert not z.c and not z2.c and q.deg()==4
            f2=((10*theta-6*a)**2-6*a*a)%p
            assert f2
            products[0]=products[0]*f2%p
            b0=2*a**3*h-3*a*a*theta*s1-30*a*theta**2*r*r+10*theta**3*r*r*(1+r)
            b1=2*a**3*r*h-3*a*a*theta*s1-30*a*theta**2*r+10*theta**3*(1+r)
            b2=-2*a**3*r*(1+r)**2-3*a*a*theta*(1+r)*s1+30*a*theta**2*r*h+10*theta**3*h*h
            for i,(B,den,exp,pad) in enumerate(zip((b0,b1,b2),xyz,(3,3,4),(21,21,13))):
                raw=2*a**3*den**3-3*a*a*theta*s1*den**2+5*a*theta**2*s2*den-10*theta**3*s3
                assert (raw-B*[h*h,r*r*h*h,r*r*(1+r)][i]).deg()==-1
                E=[sum(c*(theta*A)**j*den**(4-j) for j,c in enumerate(q.c)) for A in xyz]
                G=[W*E[1]-ab*h**4*E[2],(2*r-1)*h**4*E[2]-W*E[0],(2*r-1)*E[1]-ab*E[0]][i]
                assert G.deg()<=pad
                if B.deg()!=exp:
                    fails.append((a,theta,i,"leading"));continue
                actual=G.gcd(B)
                if arg=="both":
                    g1=C(G.c).gcd(C(B.c))
                    assert [int(g1[j]) for j in range(g1.degree()+1)]==actual.c
                if actual.deg()!=0:
                    fails.append((a,theta,i,actual.c));continue
                det=det_of_padded(B,G,exp,pad,p)
                assert det
                products[1+2*i]=products[1+2*i]*B.c[-1]%p
                products[2+2*i]=products[2+2*i]*det%p
                gd=G.gcd(3*r*r-7*r+3)
                if gd.deg()!=0:
                    gapfails[i]+=1
                else:
                    assert det_of_padded(3*r*r-7*r+3,G,2,pad,p)
                    gap[i]=gap[i]*det_of_padded(3*r*r-7*r+3,G,2,pad,p)%p
    assert not fails and gapfails==[0,0,0] and all(products+gap)
    print(p,"30 pairs / 90 fourth tests",products,"90 gap tests",gap,flush=True)
