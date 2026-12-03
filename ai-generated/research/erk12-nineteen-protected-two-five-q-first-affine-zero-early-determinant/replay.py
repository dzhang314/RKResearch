#!/usr/bin/env python3
"""Characteristic-zero finite projection certificate; no factor search in the final variable."""
from functools import reduce
from math import gcd
import sympy as s
import flint

z,r,t,x,Y=s.symbols("z r t x Y")
P=3*z*z-15*z+20
S5=lambda X:-(X*(z-2)**2+z*z-7*z+12)/P
La=lambda X:5*S5(X)+3+z
D=lambda X:(r+La(X))/5
K=lambda X:X*(X-2)*(X-z)
Er=lambda X:(X-1)*K(X)
E=lambda X:(X-r)*Er(X)
J=lambda p:s.integrate(s.expand(p),Y)
Br=J(Er(Y))
B1=J(Y*Er(Y))
Bstar=B1+La(Y)*Br
Q=s.factor(12*P*Bstar/(Y**2*(Y-2)*(Y-z)))
Mr=s.factor(-Bstar.subs(Y,r)/D(r))
C=s.factor(K(r)**2/(2*Mr))
V=s.factor(r+r*(r-1)*(2*z+1-3*r-5*C))
tau=s.factor(V*(r-2)*(r-z)/Mr)
A0=s.factor(-(C-(x-r)*tau)*Q.subs(Y,x)-6*P*D(x)*(x-2)*(x-z))
A=s.factor(A0/(x-r))
a2,a_den=s.fraction(A)
a2=s.Poly(a2,z,r,x).primitive()[1].as_expr()
assert (s.degree(a2,z),s.degree(a2,r),s.degree(a2,x))==(8,4,2)
assert not a_den.has(x)
assert s.cancel(A0.subs(x,r))==0


A1=s.factor(a2.subs(x,1))
D5=lambda v:132*v**5-330*v**4+300*v**3-120*v*v+20*v-1
S0=z*z*P*(z-2)
L=lambda y:S0*D5(2*t)+(y-2)*(8*D5(z*t)-z*z*P*D5(2*t))
Je=J(E(Y))
Sm=lambda u:s.factor(u*D(u)*D5(t*u)*S0-s.Rational(3,2)*Je.subs(Y,u)*L(u))

fr,fx=[next(f for f,m in s.factor_list(s.fraction(Sm(y))[0])[1] if s.degree(f,t)==5) for y in[r,1]]
print('old factors',s.factor(Sm(r)/fr),s.factor(Sm(s.S(1))/fx),flush=True)
M=s.resultant(fr,fx,t)
print('scale factors',[(tuple(s.degree(f,a) for a in (z,r)),m,f if s.total_degree(f)<7 else None) for f,m in s.factor_list(M)[1]],flush=True)
for f,m in s.factor_list(M)[1]:
 if s.degree(f,r)<4:continue
 N=s.resultant(f,A1,r)
 print('outer norm degree',s.degree(N,z),'factors',[(s.degree(g,z),m,g if s.degree(g,z)<=4 else None) for g,m in s.factor_list(N)[1]],flush=True)

fr=next(f for f,m in s.factor_list(s.fraction(Sm(r))[0])[1] if s.degree(f,t)==5)
raw=s.Poly(Sm(x),z,r,t,x).clear_denoms(convert=True)[1].primitive()[1].as_expr()
Zq,rem=s.div(raw,x*(x-2)*(x-z)*(x-r),x)
Zq=s.Poly(Zq,z,r,t,x).primitive()[1].as_expr()
print('fr, Zq deg',s.Poly(fr,z,r,t,x).degree_list(),s.Poly(Zq,z,r,t,x).degree_list(),flush=True)
ctx=flint.fmpz_mpoly_ctx.get(("z","r","t","x"),"lex")
def fp(f):return ctx.from_dict({m:int(c) for m,c in s.Poly(f,z,r,t,x).terms()})
def pri(f):
 co=reduce(gcd,(abs(int(c)) for c in f.to_dict().values()))
 return ctx.from_dict({m:int(c)//co for m,c in f.to_dict().items()})
R3=pri(fp(a2).resultant(fp(Zq),"x"))
print('R3',R3.degrees(),flush=True)
Ra=pri(fp(fr).resultant(R3,"t"))

M135=next(f for f,m in Ra.factor()[1] if f.degrees()==(135,85,0,0))
S2=next(f for f,m in Ra.factor()[1] if f.degrees()==(8,2,0,0))
u0=(P*(3+z+r)-5*(z*z-7*z+12))/(5*(z-2)**2)
q0=s.Poly(s.fraction(s.cancel(Q.subs(Y,u0)))[0],z,r).primitive()[1].as_expr()
assert S2.gcd(fp(q0)).degrees()==S2.degrees()==fp(q0).degrees()
ra_check=fp(z**25*(z-2)**10*r**5)*S2**5*M135
assert Ra.gcd(ra_check).degrees()==Ra.degrees()==ra_check.degrees()
g4=fp(180*r**4*z**6 - 2088*r**4*z**5 + 9780*r**4*z**4 - 23184*r**4*z**3 + 28112*r**4*z**2 - 14720*r**4*z + 1280*r**4 - 540*r**3*z**7 + 5904*r**3*z**6 - 25116*r**3*z**5 + 49176*r**3*z**4 - 33424*r**3*z**3 - 23200*r**3*z**2 + 37440*r**3*z - 6400*r**3 + 405*r**2*z**8 - 3078*r**2*z**7 + 2601*r**2*z**6 + 43452*r**2*z**5 - 181716*r**2*z**4 + 302784*r**2*z**3 - 216528*r**2*z**2 + 38080*r**2*z + 8000*r**2 - 1620*r*z**8 + 18792*r*z**7 - 87228*r*z**6 + 197160*r*z**5 - 190560*r*z**4 - 30144*r*z**3 + 192960*r*z**2 - 99200*r*z + 1620*z**8 - 20952*z**7 + 113652*z**6 - 330432*z**5 + 542432*z**4 - 476160*z**3 + 174400*z**2)
assert g4.degrees()==(8,4,0,0)
Nd=pri(M135.resultant(g4,'r'))
print('Delta0 G4 projection',Nd.degrees(),flush=True)
nfs=Nd.factor()[1]
print('G4 z factors',[(p.degrees(),m,str(p) if p.degrees()[0]<10 else '') for p,m in nfs],flush=True)

import flint
H459=next(p for p,m in nfs if p.degrees()[0]==459)
nz=fp(z**160*(z-2)**126*(z-3)**70*(3*z-5)**40*P**40*(9*z*z-46*z+60)**70*(9*z**3-39*z*z+50*z-12)**15)*H459
assert Nd.gcd(nz).degrees()==Nd.degrees()==nz.degrees()==(1120,0,0,0)
co=[0]*460
for m,b in H459.to_dict().items():co[int(m[0])]=int(b)
pks={k:f.to_dict() for k,f in dict(G4=g4,M135=M135,fr=fp(fr),R3=R3,A2=fp(a2),Zq=fp(Zq)).items()}
def run(prime):
 gp=flint.nmod_poly(co,prime)
 assert gp.degree()==459,('z leader',gp.degree())
 _,fa=gp.factor()
 assert all(m==1 for _,m in fa),('z squarefree',)
 ans=[]
 for g,_ in fa:
    FF=flint.fq_default_ctx(modulus=flint.fmpz_mod_poly_ctx(prime)(list(map(int,g.coeffs()))),var='z',fq_type='FQ_NMOD',check_modulus=False)
    CC=flint.fq_default_poly_ctx(FF)
    cv=lambda i:FF(int(i)%prime)
    Z=FF.gen();zero=FF.zero();one=FF.one()
    Y=CC([zero,one])
    def powv(u,n):
        a=[one]
        for _ in range(n):a.append(a[-1]*u)
        return a
    zz=powv(Z,135)
    def obs(k,ind,R=zero,T=zero):
        D=pks[k]
        cc=[zero]*(max(m[ind] for m in D)+1)
        RR=powv(R,max(m[1] for m in D)); TT=powv(T,max(m[2] for m in D))
        for m,a in D.items():
            b=int(a)%prime
            if not b:continue
            v=cv(b)*zz[m[0]]
            if ind!=1:v*=RR[m[1]]
            if ind!=2:v*=TT[m[2]]
            cc[m[ind]]+=v
        return CC(cc)
    a,b=obs("G4",1),obs("M135",1)
    assert a.degree()==4 and b.degree()==85,('r leaders',g.degree(),a.degree(),b.degree())
    gg=a.gcd(b)
    assert gg.degree()==1,('r gcd',g.degree(),gg.degree())
    R=-gg[0]/gg[1]
    a,b=obs("fr",2,R),obs("R3",2,R)
    assert a.degree()==5,('t leader',g.degree(),a.degree(),b.degree())
    gg=a.gcd(b)
    assert gg.degree()==1,('t gcd',g.degree(),gg.degree())
    T=-gg[0]/gg[1]
    a,b=obs("A2",3,R,T),obs("Zq",3,R,T)
    assert a.degree()==2 and b.degree()==3,('x leader',g.degree(),a.degree(),b.degree())
    gg=a.gcd(b)
    assert gg.degree()==1,('x gcd',g.degree(),gg.degree())
    X=-gg[0]/gg[1]
    P=3*Z*Z-15*Z+20
    assert not (Z*T*(Z-1)*(Z-2)*R*(R-1)*(R-2)*(R-Z)*X*(X-1)*(X-2)*(X-Z)*(X-R)*P).is_zero(),('physical guards',g.degree())
    S5=lambda y:-(y*(Z-2)**2+Z*Z-7*Z+12)/P
    D=lambda y:S5(y)+(3+Z+R)/cv(5)
    K=lambda y:y*(y-2)*(y-Z)
    Er=lambda y:(y-1)*K(y)
    E=lambda y:(y-R)*Er(y)
    Br=lambda y:y**5/cv(5)-(3+Z)*y**4/cv(4)+(2+3*Z)*y**3/cv(3)-Z*y*y
    B1=lambda y:y**6/cv(6)-(3+Z)*y**5/cv(5)+(2+3*Z)*y**4/cv(4)-2*Z*y**3/cv(3)
    Bs=lambda y:B1(y)+(5*S5(y)+3+Z)*Br(y)
    D5=lambda y:132*y**5-330*y**4+300*y**3-120*y*y+20*y-1
    JF=lambda y:cv(132)*y**7/cv(7)-55*y**6+60*y**5-30*y**4+cv(20)*y**3/cv(3)-y*y/cv(2)
    scale=D5(2*T)
    m=(8*D5(Z*T)/(Z*Z*P)-scale)/(Z-2)
    La=lambda y:scale+(y-2)*m
    assert not (scale*D(R)*D(X)).is_zero(),('scale/D guard',g.degree())
    Mr,Mx=-Bs(R)/D(R),-Bs(X)/D(X)
    assert not Mr.is_zero(),('Mr',g.degree())
    Wr,Wx=Mr+5*Br(R),Mx+5*Br(X)
    Wp,Wz=-cv(4)/cv(3),-Z**3*P/cv(12)
    g0=5*Er(R)/Mr
    Gx=Mx*(1+(X-R)*g0)
    d1=Wr*(R-2)*(R-Z)
    d2=Wx*(X-2)*(X-Z)
    assert (d1*Gx-d2*Mr).is_zero(),('Delta contradicts already',g.degree())
    lam=lambda y:JF(2*T)/Wp+(y-2)*(JF(Z*T)/Wz-JF(2*T)/Wp)/(Z-2)
    jf_det=d1*(JF(X*T)-Wx*lam(X))-d2*(JF(R*T)-Wr*lam(R))
    assert not (jf_det*d1).is_zero(),('jf pivot',g.degree(),jf_det.is_zero(),d1.is_zero())
    gamma=Mr/d1
    C=K(R)**2/(2*Mr)
    V=R+R*(R-1)*(2*Z+1-3*R-5*C)
    tau=V*(R-2)*(R-Z)/Mr
    Ps=lambda y:-K(y)*(3*y*y-2*(Z+2)*y+2*Z)-5*C*Er(y)
    f0=(5*Er(X)-g0*(Mx-5*E(X)))/E(X)
    de=(Ps(X)-tau*(Mx-5*E(X)))/E(X)
    Psi=lambda y:C-(y-R)*tau-de*D(y)
    F=lambda y:K(y)**2/2+de*Bs(y)
    G1=lambda y:1+(y-R)*g0+D(y)*f0
    G2=lambda y:f0*Bs(y)
    wd=3*La(Y)
    wn=-2*Y*D5(T*Y)
    mn=wn-5*Br(Y)*wd
    HH=Y*(Y-2)*(Y-Z)*(Y-R)*(Y-X)
    P1,p1=divmod(Psi(Y)*mn-F(Y)*wd,HH)
    P2,p2=divmod(G1(Y)*mn+G2(Y)*wd-gamma*(Y-2)*(Y-Z)*wn,HH)
    assert p1.is_zero() and p2.is_zero() and P1.degree()==2,('anchor/divisor',g.degree(),P1.degree(),p1.degree(),p2.degree())
    assert P1.gcd(P2).degree()==0,('y gcd',g.degree(),P1.gcd(P2).degree())
    ans.append((g.degree(),P2.degree()))
 return sorted(ans)
for f,nm in [(s.Poly(z-3,z),'three'),(s.Poly(3*z-5,z),'five-thirds'),(s.Poly(9*z**3-39*z*z+50*z-12,z),'cubic')]:
  root=s.solve(f.as_expr(),z)[0] if f.degree()==1 else s.CRootOf(f.as_expr(),0)
  F=s.QQ if f.degree()==1 else s.QQ.algebraic_field(root)
  Z=F.from_sympy(root)
  def spec(u,ind,R=None,X=None):
   co=[F.zero]*(int(u.degrees()[ind])+1)
   for j,a in u.to_dict().items():
    v=F(int(a))*Z**int(j[0])
    if R is not None:v*=R**int(j[1])
    if X is not None:v*=X**int(j[3])
    co[int(j[ind])]+=v
   return s.Poly.from_list(list(reversed(co)),[z,r,t,x][ind],domain=F)
  gg=s.gcd(spec(M135,1),spec(g4,1)).monic()
  print(nm,'r gcd',gg.degree(),flush=True)
  for f_r,mu in gg.factor_list()[1]:
   assert f_r.degree()==1
   R=-f_r.rep.to_list()[1]/f_r.rep.to_list()[0]
   P0=3*Z*Z-15*Z+20
   ss=lambda q:-(q*(Z-2)**2+Z*Z-7*Z+12)/P0
   D=lambda q:ss(q)+(3+Z+R)/5
   Bs=lambda q:q*q*(q-2)*(q-Z)*(-2*(3*Z*Z-9*Z+4)*q*q+(9*Z**3-21*Z*Z-8*Z+20)*q-18*Z**3+66*Z*Z-60*Z)/(12*P0)
   assert not R or R in (F.one,2*F.one,Z) or not D(R) or not Bs(R)

from hashlib import sha256
print('H459 coefficient SHA256',sha256(",".join(map(str,co)).encode()).hexdigest(),flush=True)
out=run(43)
assert out==[(d,3) for d in (1,4,36,169,249)]
print('nonzero JF pivot and true T clean11 gcd at 43',out,flush=True)
