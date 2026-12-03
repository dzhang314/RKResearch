"""Sparse rational and anchored primitive arithmetic for the first-four bank."""
# Inputs are the genuine fifth-zero/y-tap actual scalar chart.
from sys import argv
from os import environ
direct=len(argv)>1 and argv[1]=='direct'
if direct:environ["SYMPY_GROUND_TYPES"]="python"
import sympy as s
from flint import fmpz_mpoly_ctx as ctx, fmpz_poly
B=ctx.get(("x","w"),"lex")
xx,ww=B.gens()
one=B.constant(1)
def ex(a,b):
    q,r=divmod(a,b)
    assert r.is_zero()
    return q
class Q:
    def __init__(self,a=0,b=None):
        if isinstance(a,Q):
            self.a,self.b=a.a,a.b
            return
        self.a=B.constant(a) if isinstance(a,int) else a
        self.b=one if b is None else b
        assert not self.b.is_zero()
        if self.a.is_zero():
            self.b=one
        elif self.b!=one:
            u=self.a.gcd(self.b)
            self.a,self.b=ex(self.a,u),ex(self.b,u)
    def __bool__(self):return not self.a.is_zero()
    def __add__(self,v):
        v=Q(v)
        d=self.b.gcd(v.b); a,b=ex(self.b,d),ex(v.b,d)
        return Q(self.a*b+v.a*a,self.b*b)
    __radd__=__add__
    def __neg__(self):return Q(-self.a,self.b)
    def __sub__(self,v):return self+-Q(v)
    def __rsub__(self,v):return Q(v)+-self
    def __mul__(self,v):
        v=Q(v)
        if not self or not v:return Q(0)
        d=self.a.gcd(v.b); e=self.b.gcd(v.a)
        return Q(ex(self.a,d)*ex(v.a,e),ex(self.b,e)*ex(v.b,d))
    __rmul__=__mul__
    def __truediv__(self,v):
        v=Q(v); assert v
        return self*Q(v.b,v.a)
    def __rtruediv__(self,v):return Q(v)/self
    def __pow__(self,n):return Q(self.a**n,self.b**n)

x,w=Q(xx),Q(ww)
def trim(a):
    while len(a)>1 and not a[-1]:a.pop()
    return a
def add(a,b):
    return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
         for i in range(max(len(a),len(b)))])
def sc(a,k):return trim([v*k for v in a])
def su(a,b):return add(a,sc(b,-1))
def mul(a,b):
    c=[Q() for _ in range(len(a)+len(b)-1)]
    for i,v in enumerate(a):
        for j,r in enumerate(b):c[i+j]+=v*r
    return trim(c)
def I(a):return [Q()]+[v/(i+1) for i,v in enumerate(a)]
def E(a,b):
    d=Q()
    for c in reversed(a):d=d*b+c
    return d
def sn(s):return [-Q(s),Q(1)]
def hull(ss):
    h=[Q(1)]
    for s in ss:h=mul(h,sn(s))
    return h
def quo(a,b):
    h=a[:]; q=[Q() for _ in range(max(1,len(a)-len(b)+1))]
    for j in range(len(a)-len(b),-1,-1):
        v=h[j+len(b)-1]; q[j]=v
        for i,c in enumerate(b):h[i+j]-=v*c
    assert not any(h)
    return trim(q)
def ip(ss,vs):
    h=[Q()]
    for i,(s,b) in enumerate(zip(ss,vs)):
        if direct:
            r=hull(ss[:i]); h=add(h,sc(r,(b-E(h,s))/E(r,s)))
        else:
            r=hull(ss[:i]+ss[i+1:]); h=add(h,sc(r,b/E(r,s)))
    return h
C=ctx.get(("z","w","x"),"lex")
Z,W,A=C.gens()
def mp(u,j=0):return C.from_dict({(j,b,a):int(v) for (a,b),v in u.to_dict().items()})
def cle(H):
    d=one
    for a in H:d=ex(d,d.gcd(a.b))*a.b
    return sum(mp(a.a*ex(d,a.b),i) for i,a in enumerate(H)),mp(d)
def sat(r,g):
    while not r.is_zero():
        s=r.gcd(g)
        if not s.total_degree():break
        r=ex(r,s)
    return r
def pro(f,g,i):
    r=f.resultant(g,i)
    print("pro",i, tuple(map(int,r.degrees())),flush=True)
    return r
def wu(p):
    out=[0]*(p.degrees()[2]+1)
    for (i,j,k),c in p.to_dict().items():
        assert i==j==0
        out[k]=int(c)
    return fmpz_poly(out)

q2=x*x-4*x+1; m=(x-2)*(2*x-1); d0=5*x*x-14*x+5
y=-x*(x+1)/q2; mu=q2/(10*m); a0=-x*(x+1)/(5*m)-y; k=6*(x-1)**2/(5*m)
slope=1-(1+w)*(k+mu/w)
u=(y+(1+w)*a0)/slope
def zcoef(f,j):
    return C.from_dict({(0,int(b),int(a)):c for (i,b,a),c in f.to_dict().items() if int(i)==j})
from pathlib import Path
import json

def unpack(a):return {(int(k),int(j)):int(c) for (i,j,k),c in a.to_dict().items() if not i}
def coeff(P,i):return P[i] if i<len(P) else Q()

def main_identities():
    X=hull((0,));X2=mul(X,X); p3=hull((0,1,x));p4=mul(p3,sn(y))
    L=I(p3); D=su(sn(y),sc([a0,k],1+w))
    GS=sc(mul(X,p4),(1+w)*mu)
    Wr=su(GS,mul(D,L))
    b1=-E(L,1)
    assert not any(su(add(L,sc(X2,b1)),sc(mul(hull((0,0,1)),[-4*x-1,Q(3)]),Q(1)/12)))
    assert not (k+4*mu-Q(4)/5)
    assert not (E(D,u)-(1+w)*mu*u/w)
    return p3,p4,L,D,GS,Wr

def quadratic():
    p3,p4,L,D,GS,Wr=main_identities()
    N=w*E(p4,u)-E(L,u)
    delta=w*(u-y)/(1+w)
    e=delta**2*(1+w)*u*(u-x)
    if direct:
        # Divide first by X^2(X-1) in expanded form, then use Horner
        # at the exact earlier root u instead of general monic division.
        l=[x/2,-(1+x)/3,Q(1)/4]
        pr=mul(add(sc(sn(u+delta),N),sc(sn(1),e)),sc(hull((x,y)),(1+w)*mu))
        t=su(pr,sc(mul(D,l),e))
        assert len(t)==4
        k2=t[3];k1=t[2]+u*k2;k0=t[1]+u*k1
        assert not (t[0]+u*k0)
        Kd=[k0,k1,k2]
    else:
        h=add(sc(mul(sn(u+delta),GS),N),sc(mul(sn(1),Wr),e))
        Kd=quo(h,hull((0,0,1,u)))
    K,dK=cle(Kd)
    G=A*(A-1)*(A+1)*(A-2)*(2*A-1)*W*(W+1)
    for a in (q2,d0,N,u,u-1,u-x,u-y,slope):
        G*=mp(a.a)*mp(a.b)
    K=sat(K,G*dK)
    assert K.degrees()==(2,4,11)
    return [zcoef(K,j) for j in range(3)]
