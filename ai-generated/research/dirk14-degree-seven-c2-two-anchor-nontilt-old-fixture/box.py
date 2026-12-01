#!/usr/bin/env python3
"""Outward contraction for the actual non-tilted Old6+Old7 contacts."""
from flint import arb, fmpq, ctx
from sympy import Poly, Rational as R, symbols, jacobi
from fractions import Fraction as F

ctx.prec=288
A=lambda x:arb(fmpq(str(F(str(int(x) if isinstance(x,bool) else x)))))
def live(x):
    return x>0 or x<0
class AD:
    def __init__(self,v,d=0,e=0):
        self.v=v if isinstance(v,arb)else A(v)
        self.d=d if isinstance(d,arb)else A(d)
        self.e=e if isinstance(e,arb)else A(e)
    @staticmethod
    def cast(q):
        return q if isinstance(q,AD)else AD(q)
    def __add__(self,q):
        q=AD.cast(q)
        return AD(self.v+q.v,self.d+q.d,self.e+q.e)
    __radd__=__add__
    def __neg__(self):
        return AD(-self.v,-self.d,-self.e)
    def __sub__(self,q):
        return self+-AD.cast(q)
    def __rsub__(self,q):
        return AD.cast(q)+-self
    def __mul__(self,q):
        q=AD.cast(q)
        return AD(self.v*q.v,self.v*q.d+self.d*q.v,self.v*q.e+self.e*q.v)
    __rmul__=__mul__
    def __truediv__(self,q):
        q=AD.cast(q)
        assert live(q.v)
        v=self.v/q.v
        return AD(v,(self.d-v*q.d)/q.v,(self.e-v*q.e)/q.v)
    def __rtruediv__(self,q):
        return AD.cast(q)/self
    def __pow__(self,k):
        assert k>=0
        if k==0:return AD(1)
        return AD(self.v**k,k*self.v**(k-1)*self.d,k*self.v**(k-1)*self.e)

t=symbols("t")
pf=lambda x:Poly(x,t)
P=pf(t*(t**3-R(12,7)*t*t+R(6,7)*t-R(4,35)))
C=pf(t*(t-1)*(7*t-4)*(11*t*t-12*t+2)/77)
E,J,J2,J3,S,T=map(lambda p:p.integrate(), (P,C,pf(t)*C,pf(t*t)*C,pf(t*(t-1))*P,pf(t)*P))
L=pf(t*(t-1)*jacobi(6,1,1,2*t-1))
L7=pf(t*jacobi(6,1,0,1-2*t))
eta=-J3.eval(1)
def ev(poly,v):
    # AD on the left avoids arb's dispatch on the custom type.
    z=AD(0) if isinstance(v,AD)else A(0)
    for c in poly.all_coeffs(): z=z*v+A(c)
    return z
def det3(m):
    a,b,c=m
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def run(p,y):
    u=(-14*p*p+14*p-3)/(1-2*p)
    d=(4+u+3/u)/8
    m=(u-3)**2*(u+1)*(u+3)**3*(u*u+7)/(17920*u**4*(11*u-15))
    mu=56/(5*(11*u-35))
    cd,cp=ev(C,d),ev(C,p)
    bd,bp=(d-1)*(m-ev(P,d)),-(p-1)*ev(P,p)
    den0=cd*bp-cp*bd
    tp=(cd*(ev(E,p)-ev(T,p))-bd*ev(J,p))/den0
    td=(bp*ev(J,p)-cp*(ev(E,p)-ev(T,p)))/den0
    rp=d*cd*td+p*cp*tp-ev(J2,p)
    sp=d*d*cd*td+p*p*cp*tp-ev(J3,p)-rp*A(C.nth(4))
    lam=rp/ev(L,p)
    sig=(sp-ev(L7,p)*A(eta))/ev(L,p)
    labels=[d,p,y]
    cc=[cd,cp,ev(C,y)]
    bb=[bd,bp,-(y-1)*ev(P,y)]
    M=[cc,bb,[u*((1-mu)*a+b)for u,a,b in zip(labels,cc,bb)]]
    vv=[ev(J,y),ev(E,y)-ev(T,y),(1-mu)*ev(J2,y)-ev(S,y)]
    den=det3(M)
    sol=[det3([[vv[i] if j==k else M[i][j] for j in range(3)]for i in range(3)])/den for k in range(3)]
    ry=sum(u*a*b for u,a,b in zip(labels,cc,sol))-ev(J2,y)
    sy=sum(u*u*a*b for u,a,b in zip(labels,cc,sol))-ev(J3,y)-ry*A(C.nth(4))
    g=[ry-lam*ev(L,y),sy-ev(L7,y)*A(eta)-sig*ev(L,y)]
    return locals()
def target(x,y):
    d=run(AD(x,1,0),AD(y,0,1))["g"]
    return [u.v for u in d],[[u.d,u.e]for u in d]
def inv(M):
    a,b=M
    dd=a[0]*b[1]-a[1]*b[0]; assert live(dd)
    return [[b[1]/dd,-a[1]/dd],[-b[0]/dd,a[0]/dd]]
def dot(a,b):
    return sum((u*v for u,v in zip(a,b)),A(0))
def contraction(cs,rad):
    f,J0=target(*cs)
    pre=[[u.mid()for u in row]for row in inv(J0)]
    X=[arb(u,rad)for u in cs]
    _,JJ=target(*X)
    defect=[[A(i==j)-dot(pre[i],[JJ[k][j]for k in range(2)])for j in range(2)]for i in range(2)]
    for i in range(2):
        assert sum(abs(u)for u in defect[i])<A(F(1,4))
        assert abs(dot(pre[i],f))<rad/4
    D=run(*X)
    q=[A(0),A(F(4,7)),(6-A(14).sqrt())/11,(6+A(14).sqrt())/11,A(1),D["d"],*X]
    assert all(live(a-b)for i,a in enumerate(q)for b in q[i+1:])
    assert live(D["m"]) and live(D["rp"]) and live(D["sig"])
    return X,D
