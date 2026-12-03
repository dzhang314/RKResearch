#!/usr/bin/env python3
import flint
from functools import reduce
from operator import mul
from math import gcd
ctx=flint.fmpq_mpoly_ctx.get(("Y","x","r","z"),"lex")
c=lambda j,k=1:ctx.constant(flint.fmpq(j,k))
O=c(1);Z=c(0)
def exact(a,b):
 q,m=divmod(a,b)
 assert m.is_zero()
 return q
class RQ:
    __slots__=('a','b')
    def __init__(self,a,b=O,clean=False):
        self.a=a if isinstance(a,flint.fmpq_mpoly) else c(a)
        self.b=b if isinstance(b,flint.fmpq_mpoly) else c(b)
        if self.a.is_zero():
            self.b=O
        elif clean and not self.b.is_constant():
            g=self.a.gcd(self.b)
            if not g.is_constant():
                self.a=exact(self.a,g)
                self.b=exact(self.b,g)
    def __add__(self,t):
        t=t if isinstance(t,RQ) else RQ(t)
        d=self.b.gcd(t.b)
        if self.b==t.b:return RQ(self.a+t.a,self.b,True)
        s0,s1=exact(self.b,d),exact(t.b,d)
        return RQ(s0*t.a+s1*self.a,self.b*s1,True)
    __radd__=__add__
    def __neg__(self):return RQ(-self.a,self.b)
    def __sub__(self,t):return self+(-t if isinstance(t,RQ) else -RQ(t))
    def __rsub__(self,t):return -self+(t if isinstance(t,RQ) else RQ(t))
    def __mul__(self,t):
        t=t if isinstance(t,RQ) else RQ(t)
        f,g=self.a.gcd(t.b),t.a.gcd(self.b)
        return RQ(exact(self.a,f)*exact(t.a,g),exact(self.b,g)*exact(t.b,f))
    __rmul__=__mul__
    def __truediv__(self,t):
        t=t if isinstance(t,RQ) else RQ(t)
        return self*RQ(t.b,t.a)
    def __rtruediv__(self,t):
        return RQ(t)*RQ(self.b,self.a)
    def __pow__(self,n):
        return RQ(self.a**n,self.b**n)
    def ev(self,y):
        # Integral here uses the same band and denominator has Y-degree zero.
        return sum((RQ(ctx.from_dict({(0,j,k,l):v}),self.b)*y**i for (i,j,k,l),v in self.a.to_dict().items()),RQ(0))
    def J(self):
        assert self.b.degrees()[0]==0
        return RQ(ctx.from_dict({(i+1,j,k,l):v/(i+1) for (i,j,k,l),v in self.a.to_dict().items()}),self.b)
    def q(self,h):
        assert h.b==O and self.b.degrees()[0]==0
        a,rr=divmod(self.a,h.a)
        assert rr.is_zero() or rr.degrees()[0]<5
        return RQ(a,self.b,True)
    def factor_num(self):
        return self.a.factor()
Y,x,r,z=map(RQ,ctx.gens())
Pz=3*z*z-15*z+20
S=lambda q:-(q*(z-2)**2+z*z-7*z+12)/Pz
D=lambda q:S(q)+(3+z+r)/5
K3=lambda q:q*(q-2)*(q-z)
Er=lambda q:(q-1)*K3(q)
E=lambda q:(q-r)*Er(q)
Br=lambda q:q**5/5-(3+z)*q**4/4+(2+3*z)*q**3/3-z*q*q
B1=lambda q:q**6/6-(3+z)*q**5/5+(2+3*z)*q**4/4-2*z*q**3/3
Bs=lambda q:B1(q)+(5*S(q)+3+z)*Br(q)
Mr=-Bs(r)/D(r)
Mx=-Bs(x)/D(x)
C=K3(r)**2/(2*Mr)
V=r+r*(r-1)*(2*z+1-3*r-5*C)
ta=V*(r-2)*(r-z)/Mr
Ps=lambda q:-K3(q)*(3*q*q-2*(z+2)*q+2*z)-5*C*Er(q)
de=(Ps(x)-ta*(Mx-5*E(x)))/E(x)
A=lambda q:C-ta*(q-r)-de*D(q)
F=lambda q:K3(q)**2/2+de*Bs(q)
g0=5*Er(r)/Mr
f0=(5*Er(x)-g0*(Mx-5*E(x)))/E(x)
g1=lambda q:1+(q-r)*g0+D(q)*f0
g2=lambda q:f0*Bs(q)
Gr=Mr
Gx=Mx*(1+(x-r)*g0)
W= [-RQ(4)/3,-z**3*Pz/12,Mr+5*Br(r),Mx+5*Br(x)]
sc=[RQ(2),z,r,x]
bell=lambda q:(q-2)*(q-z)
d1=W[2]*bell(r)
d2=W[3]*bell(x)
Del=d1*Gx-d2*Gr
H=reduce(mul,(Y-a for a in sc),Y)
M=RQ(0)
for i,a in enumerate(sc):
    u=Y/a
    for j,q in enumerate(sc):
        if i!=j:u*= (Y-q)/(a-q)
    M+=W[i]*u
YA,YF,YA1,YA2=A(Y),F(Y),g1(Y),g2(Y)
BB=Br(Y)
def prim(m):
    jp=m.J()
    v1,v2=jp.ev(RQ(2))/W[0],jp.ev(z)/W[1]
    lam=v1+(Y-2)*(v2-v1)/(z-2)
    uh=jp.ev(r)-W[2]*lam.ev(r)
    vh=jp.ev(x)-W[3]*lam.ev(x)
    gamma=uh*Gx-vh*Gr
    kap=d1*vh-d2*uh
    qp=lam*Del+gamma*bell(Y)
    yy=(Del*jp-5*BB*qp-kap*YA2)*YA-(qp+kap*YA1)*YF
    return yy.q(H)

Q2=lambda q:-2*(3*z*z-9*z+4)*q*q+(9*z**3-21*z*z-8*z+20)*q-18*z**3+66*z*z-60*z
a2=(-(C-(x-r)*ta)*Q2(x)-6*Pz*D(x)*(x-2)*(x-z))/(x-r)
assert a2.a.degrees()==(0,2,4,8)
answers=[prim(X) for X in [H,Y*H,-M,-Y*M]]
for j in [0,2]:
    assert answers[j].a.gcd(a2.a).degrees()==a2.a.degrees()
g=(r**2*x**2*(r-2)*(r-z)*(x-2)*(x-z)*(x-r)).a
def strip_guard(p):
    co,f=p.factor()
    yy=[(a,m) for a,m in f if a.degrees()[0]>0]
    assert len(yy)==1 and yy[0][1]==1
    C=yy[0][0]
    rest=reduce(mul,(a**m for a,m in f if a.degrees()[0]==0),O)
    assert rest.gcd(g).degrees()==rest.degrees()==g.degrees()
    return C
C1=strip_guard(answers[1].a)
C2=strip_guard(answers[3].a)
assert C1.degrees()==(3,8,10,18)
assert C2.degrees()==(3,9,12,24)
def coeff(p,j):
    return ctx.from_dict({(0,b,c,d):v for (a,b,c,d),v in p.to_dict().items() if a==j})
k1=[coeff(C1,j) for j in range(4)]
k2=[coeff(C2,j) for j in range(4)]
for i in range(4):
    for j in range(i+1,4):
        w=k1[i]*k2[j]-k1[j]*k2[i]
        assert w.gcd(a2.a).degrees()==a2.a.degrees()
assert C1.gcd(a2.a).degrees()!=a2.a.degrees()
assert C2.gcd(a2.a).degrees()!=a2.a.degrees()
print('true first two-wall projection: two tautologies, two cubics with all six minors divisible by A2',flush=True)
