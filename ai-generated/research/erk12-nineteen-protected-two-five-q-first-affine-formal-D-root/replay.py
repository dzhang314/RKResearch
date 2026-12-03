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


D5=lambda v:132*v**5-330*v**4+300*v**3-120*v*v+20*v-1
S0=z*z*P*(z-2)
L=lambda y:S0*D5(2*t)+(y-2)*(8*D5(z*t)-z*z*P*D5(2*t))
Je=J(E(Y))
Sm=lambda u:s.factor(u*D(u)*D5(t*u)*S0-s.Rational(3,2)*Je.subs(Y,u)*L(u))

fr=next(f for f,m in s.factor_list(s.fraction(Sm(r))[0])[1] if s.degree(f,t)==5)
raw=s.Poly(Sm(x),z,r,t,x).clear_denoms(convert=True)[1].primitive()[1].as_expr()
Zq,rem=s.div(raw,x*(x-2)*(x-z)*(x-r),x)
Zq=s.Poly(Zq,z,r,t,x).primitive()[1].as_expr()
ctx=flint.fmpz_mpoly_ctx.get(("z","r","t","x"),"lex")
def fp(f):return ctx.from_dict({m:int(c) for m,c in s.Poly(f,z,r,t,x).terms()})
def pri(f):
 co=reduce(gcd,(abs(int(c)) for c in f.to_dict().values()))
 return ctx.from_dict({m:int(c)//co for m,c in f.to_dict().items()})
Z0,R0,T0,X0=ctx.gens()
P0=3*Z0*Z0-15*Z0+20
d0=P0*(3+Z0+R0)-5*(Z0*Z0-7*Z0+12)
d1=-5*(Z0-2)**2
def cf(a,i,j=3):
 return ctx.from_dict({tuple(0 if h==j else u for h,u in enumerate(m)):v for m,v in a.to_dict().items() if m[j]==i})
def quotient(u):
 n=int(u.degrees()[3])
 hs=[cf(u,j) for j in range(n+1)]
 num=hs[n];q=num
 for i in range(n-1,0,-1):
    num=d1**(n-i)*hs[i]-d0*num
    q=d1*q*X0+num
 rem=d1**n*hs[0]-d0*num
 return pri(q),rem

# Synthetic division by d1*x+d0; its slope is a known unit at
# the actual normalized z.
a1,ar=quotient(fp(a2))
a=(P*(3+z+r)-5*(z*z-7*z+12))/(5*(z-2)**2)
qnum=s.fraction(s.factor(Q.subs(Y,a)))[0]
G2=next(f for f,m in fp(qnum).factor()[1] if f.degrees()==(8,2,0,0))
assert pri(fp(qnum)) in (pri(G2),-pri(G2))
assert ar.gcd(G2).degrees()==G2.degrees()
l=cf(a1,1)
u=cf(a1,0)
assert a1.degrees()==(int(a1.degrees()[0]),int(a1.degrees()[1]),0,1)
assert pri(fp(a2)*d1**2-ar) in (pri((d1*X0+d0)*a1),-pri((d1*X0+d0)*a1))
leader_loss=pri(G2.resultant(l,"r").gcd(G2.resultant(u,"r")))
assert leader_loss in (
 fp((3*z-5)*(3*z*z-9*z+4)*(z-3)**2*P**2*(9*z*z-46*z+60)**2*z**4*(z-2)**9),
 -fp((3*z-5)*(3*z*z-9*z+4)*(z-3)**2*P**2*(9*z*z-46*z+60)**2*z**4*(z-2)**9),
)
assert s.factor(Sm(r)/fr).is_rational_function(z,r)
print("r marker calibration factor",s.factor(Sm(r)/fr),flush=True)
print("guarded clean-ten denominator",s.factor(a_den),flush=True)
C3=pri(a1.resultant(fp(Zq),"x"))
assert C3.degrees()==(38,15,5,0)
PZ=pri(fp(fr).resultant(C3,"t"))
assert PZ.degrees()==(210,95,0,0)
pro=pri(G2.resultant(PZ,"r"))
assert pro.degrees()==(1015,0,0,0)
fac=pro.factor()[1]
fields={d:next(g for g,m in fac if g.degrees()[0]==d) for d in (23,284)}
rest=fp((3*z-5)**20*(3*z*z-9*z+4)**30*(z-3)**35*(9*z*z-46*z+60)**35*
        P**65*z**100*(z-2)**181*(27*z**4-261*z**3+956*z*z-1580*z+1000)**5)
chk=pri(rest*fields[23]**5*fields[284])
assert pro in (chk,-chk)
print("G2 affine projection and exact factor census",pro.degrees()[0],flush=True)

from sympy import QQ
def spec(f,ind,K,Z,R=None):
    n=int(f.degrees()[ind])
    arr=[K.zero]*(n+1)
    zp=[K.one]
    for _ in range(int(f.degrees()[0])):zp.append(zp[-1]*Z)
    rp=[K.one]
    if R is not None:
      for _ in range(int(f.degrees()[1])):rp.append(rp[-1]*R)
    for m,c in f.to_dict().items():
      u=K(int(c))*zp[m[0]]
      if R is not None:u*=rp[m[1]]
      arr[m[ind]]+=u
    return s.Poly.from_list(arr[::-1],(z,r,t,x)[ind],domain=K)

def zv(F):
 return s.Poly(F.to_dict() and sum(int(c)*z**m[0] for m,c in F.to_dict().items()) or 0,z)

def vals(G,K):
 coef,fac=G.factor_list()
 return [-g.rep.to_list()[1]/g.rep.to_list()[0] for g,p in fac if g.degree()==1], [(g.degree(),p) for g,p in fac]


for label,projection,normal in [('affine drop',leader_loss,False),('saturated scale',pro,True)]:
  for f,mu in projection.factor()[1]:
    pol=zv(f);d=pol.degree()
    if d in (23,284):
      assert normal
      continue
    n=pol.count_roots(-s.oo,s.oo)
    if not n:continue
    z0=s.solve(pol.as_expr(),z)[0] if d==1 else s.CRootOf(pol.as_expr(),0)
    if z0 in (0,1,2):continue
    K=QQ if d==1 else QQ.algebraic_field(z0)
    Z=K.from_sympy(z0)
    rg=s.gcd(spec(G2,1,K,Z),spec(PZ if normal else l,1,K,Z))
    if not normal:rg=s.gcd(rg,spec(u,1,K,Z))
    if pol.monic()==s.Poly(3*z*z-9*z+4,z,domain=QQ).monic():
       assert rg.degree()==0
       continue
    opts,ds=vals(rg,K)
    assert ds==[(1,1)]
    R,=opts
    assert (Z==K(5)/3 and R==0) or (Z==3 and R==4)
    DD=lambda y:-(y*(Z-2)**2+Z**2-7*Z+12)/(3*Z**2-15*Z+20)+(3+Z+R)/5
    assert not DD(R)
print("both real small-fibre lists strictly excluded",flush=True)

p=zv(next(f for f,m in pro.factor()[1] if f.degrees()[0]==23))
z0=s.CRootOf(p.as_expr(),0)
K=QQ.algebraic_field(z0)
Z=K.from_sympy(z0)
A,B=spec(G2,1,K,Z),spec(PZ,1,K,Z)
gg=s.gcd(A,B)
assert gg.degree()==1
for R in vals(gg,K)[0]:
  lc=spec(l,2,K,Z,R).rep.to_list()[-1]
  ct=spec(u,2,K,Z,R).rep.to_list()[-1]
  assert lc
  X=-ct/lc
  DF=lambda v:-(v*(Z-2)**2+Z**2-7*Z+12)/(3*Z**2-15*Z+20)+(3+Z+R)/5
  assert DF(R) and not DF(X)
print('degree23: exact forbidden D(x)=0',flush=True)

import hashlib
def data(F):
 co=[0]*(int(F.degrees()[0])+1)
 for (i,zero,_,__),v in F.to_dict().items():
  assert not(zero or _ or __)
  co[i]=int(v)
 return co
pks={k:a.to_dict() for k,a in dict(G2=G2,l=l,u=u,PZ=PZ,fr=fp(fr),C3=C3).items()}
assert hashlib.sha256(','.join(map(str,data(fields[23]))).encode()).hexdigest()=='e1b3baed6603674ac941f47fdb9ad3f5acc5451ea81b9fc7a96b8baa65943a29'
assert hashlib.sha256(','.join(map(str,data(fields[284]))).encode()).hexdigest()=='f777742f6fa3e815fce9f34b5fd24137ea33c08b2f27db5ed1630eb2ac7bbd39'
def check(h,prime):
 hp=flint.nmod_poly(data(h),prime)
 if hp.degree()!=h.degrees()[0]:return ['z degree']
 _,fac=hp.factor()
 if not all(m==1 for _,m in fac):return ['z repeated']
 rows=[]
 for g,_ in fac:
    F=flint.fq_default_ctx(modulus=flint.fmpz_mod_poly_ctx(prime)(list(map(int,g.coeffs()))),var='z',fq_type='FQ_NMOD',check_modulus=False)
    CP=flint.fq_default_poly_ctx(F)
    cv=lambda i:F(int(i)%prime)
    Z=F.gen();zero=F.zero();one=F.one()
    Y=CP([zero,one])
    def powers(a,n):
      w=[one]
      for _ in range(n):w.append(w[-1]*a)
      return w
    zz=powers(Z,210)
    def obs(k,ind,R=zero,T=zero):
        D=pks[k]
        cc=[zero]*(max(m[ind] for m in D)+1)
        RR=powers(R,max(m[1] for m in D)); TT=powers(T,max(m[2] for m in D))
        for m,a in D.items():
            b=int(a)%prime
            if not b:continue
            v=cv(b)*zz[m[0]]
            if ind!=1:v*=RR[m[1]]
            if ind!=2:v*=TT[m[2]]
            cc[m[ind]]+=v
        return CP(cc)
    a,b=obs("G2",1),obs("PZ",1)
    if a.degree()!=2:
       rows.append((g.degree(),'r leader',a.degree(),b.degree()));continue
    rg=a.gcd(b)
    if rg.degree()!=1:
       rows.append((g.degree(),'r gcd',rg.degree()));continue
    R=-rg[0]/rg[1]
    lc=obs("l",2,R)[0]; ct=obs("u",2,R)[0]
    if lc.is_zero():rows.append((g.degree(),'x leader',ct.is_zero()));continue
    X=-ct/lc
    a,b=obs("fr",2,R),obs("C3",2,R)
    if a.degree()!=5:
       rows.append((g.degree(),'t leader',a.degree(),b.degree()));continue
    tg=a.gcd(b)
    if tg.degree()<=0:
       rows.append((g.degree(),'t gcd',tg.degree()));continue
    p=3*Z**2-15*Z+20
    if (Z*(Z-1)*(Z-2)*R*(R-1)*(R-2)*(R-Z)*X*(X-1)*(X-2)*(X-Z)*(X-R)*p).is_zero():
       rows.append((g.degree(),'clock guard'));continue
    S=lambda v:-(v*(Z-2)**2+Z**2-7*Z+12)/p
    D=lambda v:S(v)+(3+Z+R)/cv(5)
    K=lambda v:v*(v-2)*(v-Z)
    Er=lambda v:(v-1)*K(v)
    E=lambda v:(v-R)*Er(v)
    Br=lambda v:v**5/cv(5)-(3+Z)*v**4/cv(4)+(2+3*Z)*v**3/cv(3)-Z*v*v
    B1=lambda v:v**6/cv(6)-(3+Z)*v**5/cv(5)+(2+3*Z)*v**4/cv(4)-2*Z*v**3/cv(3)
    Bs=lambda v:B1(v)+(5*S(v)+3+Z)*Br(v)
    D5=lambda v:132*v**5-330*v**4+300*v**3-120*v*v+20*v-1
    if (D(R)*D(X)).is_zero():rows.append((g.degree(),'D guard'));continue
    Mr,Mx=-Bs(R)/D(R),-Bs(X)/D(X)
    if Mr.is_zero():rows.append((g.degree(),'M guard'));continue
    Cs=K(R)**2/(2*Mr); V=R+R*(R-1)*(2*Z+1-3*R-5*Cs); tau=V*(R-2)*(R-Z)/Mr
    Ps=lambda v:-K(v)*(3*v*v-2*(Z+2)*v+2*Z)-5*Cs*Er(v)
    de=(Ps(X)-tau*(Mx-5*E(X)))/E(X)
    Psi=lambda v:Cs-(v-R)*tau-de*D(v)
    Fs=lambda v:K(v)**2/2+de*Bs(v)
    G0=5*Er(R)/Mr
    f0=(5*Er(X)-G0*(Mx-5*E(X)))/E(X)
    g1=lambda v:1+G0*(v-R)+f0*D(v)
    g2=lambda v:f0*Bs(v)
    Wp,Wz=-cv(4)/3,-Z**3*p/12
    Wr,Wx=Mr+5*Br(R),Mx+5*Br(X)
    Gr,Gx=Mr,Mx*(1+(X-R)*G0)
    bl=lambda v:(v-2)*(v-Z)
    d1,d2=Wr*bl(R),Wx*bl(X)
    DL=d1*Gx-d2*Gr
    H=Y*(Y-2)*(Y-Z)*(Y-R)*(Y-X)
    pj=CP([zero]+[a/cv(j+1) for j,a in enumerate((Y*H).coeffs())])
    v1,v2=pj(cv(2))/Wp,pj(Z)/Wz
    la=lambda v:v1+(v-2)*(v2-v1)/(Z-2)
    a,b=pj(R)-Wr*la(R),pj(X)-Wx*la(X)
    c1=DL*la(Y)+(a*Gx-b*Gr)*bl(Y)
    c2=d1*b-d2*a
    scalepoly=(DL*pj-5*Br(Y)*c1-c2*g2(Y))*Psi(Y)-(c1+c2*g1(Y))*Fs(Y)
    jg,jr=divmod(scalepoly,H)
    assert jr.is_zero()
    # Every coefficient in the local t ring remains exact before taking
    # a small norm; FLINT polynomials here have degrees at most five.
    if jg.degree()!=3:
       rows.append((g.degree(),'y leader',jg.degree(),tg.degree()));continue
    c=[[],[],[]]
    for j,dj in enumerate([-1,20,-120,300,-330,132]):
      lj=cv(dj)*(cv(2)**j+(Y-2)*(8*Z**j/(Z**2*p)-cv(2)**j)/(Z-2))
      wd=3*lj; wn=-cv(2*dj)*Y**(j+1)
      mg,mrem=divmod(Psi(Y)*(wn-5*Br(Y)*wd)-Fs(Y)*wd,H)
      assert mg.degree()<=2
      for i in range(3): c[i].append(mg[i])
    c=[CP(a) for a in c]
    M=[]
    for k in range(3):
      aux=[(Y**(k+i))%jg for i in range(3)]
      M.append([sum((c[i]*aux[i][j] for i in range(3)),CP([])) for j in range(3)])
    a,b,c=M
    norm=a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
    ng=tg.gcd(norm)
    rows.append((g.degree(),'norm gcd',ng.degree(),tg.degree(),'delta',not DL.is_zero()))
 return sorted(rows)

places=check(fields[284],13)
assert places==[(deg,'norm gcd',0,1,'delta',True) for deg in (3,6,7,15,25,36,41,69,82)]
print("degree284: primitive/marker GCD at each mod13 place",places,flush=True)
