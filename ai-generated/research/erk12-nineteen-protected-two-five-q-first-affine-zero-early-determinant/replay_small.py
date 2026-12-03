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
print("early factors",[(p.degrees(),m) for p,m in Del.factor_num()[1]],flush=True)
gdet=next(p for p,m in Del.factor_num()[1] if p.degrees()[-1]==7)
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
weights=[]
nx=[]
for p in weights:
    q=prim(p)
    factors=q.factor_num()[1]
    print("view y degree",q.a.degrees(),[(v.degrees(),m) for v,m in factors],flush=True)
    yy=[v for v,m in factors if v.degrees()[0]>0]
    assert len(yy)==1
    nx.append(yy[0])

Q2=lambda q:-2*(3*z*z-9*z+4)*q*q+(9*z**3-21*z*z-8*z+20)*q-18*z**3+66*z*z-60*z
a2=(-(C-(x-r)*ta)*Q2(x)-6*Pz*D(x)*(x-2)*(x-z))/(x-r)
print("true quadratic",a2.a.degrees(),flush=True)
guardn=a2.a.resultant(gdet,"x")
print("Delta0 norm",guardn.degrees(),[(f.degrees(),m) for f,m in guardn.factor()[1]],flush=True)

G2=next(g for g,m in guardn.factor()[1] if g.degrees()==(0,0,2,8))
G3=next(g for g,m in guardn.factor()[1] if g.degrees()==(0,0,3,1))
G4=next(g for g,m in guardn.factor()[1] if g.degrees()==(0,0,4,8))
guarded=r.a*z.a*G2*G3*G4**2*Q2(r).a**4
assert guardn.gcd(guarded).degrees()==guardn.degrees()==guarded.degrees()
def coeff(f,i,j=1):
 return ctx.from_dict({tuple(0 if h==j else u for h,u in enumerate(m)):v for m,v in f.to_dict().items() if m[j]==i})
def byline(f,alpha):
 n=int(f.degrees()[1])
 acc=RQ(coeff(f,n)); q=acc
 for i in range(n-1,0,-1):
  acc=RQ(coeff(f,i))+alpha*acc
  q=q*x+acc
 rr=RQ(coeff(f,0))+alpha*acc
 return q,rr
Du=(Pz*(r+3+z)-5*(z*z-7*z+12))/(5*(z-2)**2)
assert Q2(Du).a.gcd(G2).degrees()==Q2(Du).a.degrees()==G2.degrees()

import sympy as s
from sympy import QQ
zz,rr,xx,tt=s.symbols('z r x t')
def zv(f):
 a=[0]*(int(f.degrees()[3])+1)
 for (i,j,k,l),u in f.to_dict().items():
    assert i==j==k==0
    a[int(l)]=s.Rational(str(u))
 return s.Poly.from_list(list(reversed(a)),zz,domain=QQ)
def spec(P,K,z0,v,r0=None):
 # Univariate in r if r0 omitted, otherwise univariate in x.
 cc=[K.zero]*(int(P.degrees()[v])+1)
 zp=[K.one]
 for _ in range(int(P.degrees()[3])):zp.append(zp[-1]*z0)
 rp=[K.one]
 if r0 is not None:
    for _ in range(int(P.degrees()[2])):rp.append(rp[-1]*r0)
 for (i,j,k,l),a in P.to_dict().items():
    assert not i
    assert v==1 or (v==2 and not j)
    val=K.convert(s.Rational(str(a)))*zp[int(l)]
    if r0 is not None:val*=rp[int(k)]
    cc[int(j if v==1 else k)]+=val
 return s.Poly.from_list(list(reversed(cc)),xx if v==1 else rr,domain=K)
def vals(g,K):
 C,F=g.factor_list()
 if any(f.degree()>1 for f,m in F):return None
 return [-f.rep.to_list()[1]/f.rep.to_list()[0] for f,m in F]
for key,g,u,degree in [('G2',G2,Du,151),('G3',G3,r,67)]:
 aa,ar=byline(a2.a,u); bb,br=byline(gdet,u)
 assert ar.a.gcd(g).degrees()==g.degrees() and br.a.gcd(g).degrees()==g.degrees()
 nextn=aa.a.resultant(bb.a,'x')
 nz=g.resultant(nextn,'r')
 assert nz.degrees()==(0,0,0,degree)
 for f,m in nz.factor()[1]:
    fp=zv(f); deg=fp.degree()
    if fp.count_roots(-s.oo,s.oo)==0:continue
    if deg==1:
        z0=s.solve(fp.as_expr(),zz)[0]
        if z0 in (0,1,2):continue
        K=QQ
    else:
        z0=s.CRootOf(fp.as_expr(),0)
        K=QQ.algebraic_field(z0)
    Z0=K.from_sympy(z0); P0=3*Z0*Z0-15*Z0+20
    rg=s.gcd(spec(g,K,Z0,2),spec(nextn,K,Z0,2))
    options=vals(rg,K)
    print(key,'z factor',deg,'z',str(fp.as_expr())[:50],'r gcd',rg.degree(),flush=True)
    assert options is not None
    for R0 in options:
        if not R0 or R0 in (K.one,2*K.one,Z0):
             print('guard r',K.to_sympy(R0));continue
        sf=lambda y:-(y*(Z0-2)**2+Z0*Z0-7*Z0+12)/P0
        df=lambda y:sf(y)+(3+Z0+R0)/5
        kf=lambda y:y*(y-2)*(y-Z0)
        bf=lambda y:y**5/5-(3+Z0)*y**4/4+(2+3*Z0)*y**3/3-Z0*y*y
        b1=lambda y:y**6/6-(3+Z0)*y**5/5+(2+3*Z0)*y**4/4-2*Z0*y**3/3
        bsf=lambda y:b1(y)+(5*sf(y)+3+Z0)*bf(y)
        if not df(R0) or not bsf(R0):
             print('guard Dr/Mr',bool(df(R0)),bool(bsf(R0)));continue
        xg=s.gcd(spec(aa.a,K,Z0,1,R0),spec(bb.a,K,Z0,1,R0))
        xopts=vals(xg,K)
        print(' x gcd',xg.degree(),flush=True)
        assert xopts is not None
        for X0 in xopts:
            if not X0 or X0 in (K.one,2*K.one,Z0,R0) or not df(X0):
                print('guard x',bool(X0),[X0==a for a in (K.one,2*K.one,Z0,R0)],bool(df(X0)));continue
            wr=-(b1(R0)-R0*bf(R0))/df(R0); wx=-(b1(X0)-R0*bf(X0))/df(X0)
            cv=lambda a,b=1:K(a)/b
            dm=lambda a,j:cv([-1,20,-120,300,-330,132][j])*a**j
            l=lambda y,j:dm(cv(2),j)+(y-2)*(8*dm(Z0,j)/(Z0*Z0*P0)-dm(cv(2),j))/(Z0-2)
            def ft(y,W):
                return s.Poly.from_list(list(reversed([y*dm(y,j)+cv(3,2)*W*l(y,j) for j in range(6)])),tt,domain=K)
            tg=s.gcd(ft(R0,wr),ft(X0,wx)).monic()
            assert tg.degree()==0
            print(' independent original scale gcd 1',flush=True)

print('exact determinant-zero first two families exhausted',flush=True)
