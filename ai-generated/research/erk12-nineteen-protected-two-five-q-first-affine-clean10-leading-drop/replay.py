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


a,b,c=[cf(fp(a2),i) for i in (2,1,0)]

assert all(g.degrees()==(8,4,0,0) for g in (a,b,c))
assert s.factor(Q.subs(Y,2)+4*(z-2))==0
assert s.factor(Q.subs(Y,z)-z*(z-2)*P)==0
assert s.factor(a_den/Q.subs(Y,r)**2)==5
R3=pri(fp(a2).resultant(fp(Zq),"x"))
print('R3',R3.degrees(),flush=True)
Ra=pri(fp(fr).resultant(R3,"t"))
M135=next(f for f,m in Ra.factor()[1] if f.degrees()==(135,85,0,0))
print('got M135',M135.degrees(),flush=True)
Dra=pri(a.resultant(M135,"r"))
assert Dra.degrees()==(1120,0,0,0)
import hashlib
def data(F):
 co=[0]*(int(F.degrees()[0])+1)
 for (i,zero,_,__),v in F.to_dict().items():
  assert not(zero or _ or __)
  co[i]=int(v)
 return co
fac=Dra.factor()[1]
fields={d:next(g for g,k in fac if g.degrees()[0]==d) for d in [170,289]}
pks={k:u.to_dict() for k,u in dict(A=a,M=M135,B=b,C=c,fr=fp(fr),Zq=fp(Zq)).items()}

rest=fp((9*z**3-39*z*z+50*z-12)**15*(3*z-5)**40*P**40*
        (z-3)**70*(9*z*z-46*z+60)**70*(z-2)**126*z**160)
chk=pri(rest*fields[170]*fields[289])
assert Dra in (chk,-chk)
assert hashlib.sha256(','.join(map(str,data(fields[170]))).encode()).hexdigest()=='1c2d50731d7b74128d93f91a4f9177119a0580518182897686b5c4e801a0eab7'
assert hashlib.sha256(','.join(map(str,data(fields[289]))).encode()).hexdigest()=='01d815b56f33f2f128fd674fe433daceb51aafe161e37d7cf6f1bf045ad4178a'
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
    def obs(k,ind,R=zero,T=zero,X=zero):
        D=pks[k]
        cc=[zero]*(max(m[ind] for m in D)+1)
        RR=powers(R,max(m[1] for m in D)); TT=powers(T,max(m[2] for m in D)); XX=powers(X,max(m[3] for m in D))
        for m,a in D.items():
            b=int(a)%prime
            if not b:continue
            v=cv(b)*zz[m[0]]
            if ind!=1:v*=RR[m[1]]
            if ind!=2:v*=TT[m[2]]
            if ind!=3:v*=XX[m[3]]
            cc[m[ind]]+=v
        return CP(cc)
    a,b=obs("A",1),obs("M",1)
    if a.degree()!=4:
       rows.append((g.degree(),'r leader',a.degree(),b.degree()));continue
    rg=a.gcd(b)
    if rg.degree()!=1:
       rows.append((g.degree(),'r gcd',rg.degree()));continue
    R=-rg[0]/rg[1]
    lc=obs("B",2,R)[0]; ct=obs("C",2,R)[0]
    if lc.is_zero():rows.append((g.degree(),'x leader',ct.is_zero()));continue
    X=-ct/lc
    a,b=obs("fr",2,R),obs("Zq",2,R,X=X)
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

    if jg.degree()!=2 or tg.degree()!=1:
       rows.append((g.degree(),'y degree',jg.degree(),tg.degree()));continue
    T=-tg[0]/tg[1]
    La=lambda v:D5(2*T)+(v-2)*(8*D5(Z*T)/(Z**2*p)-D5(2*T))/(Z-2)
    wd=3*La(Y)
    wn=-2*Y*D5(T*Y)
    mg,mr=divmod(Psi(Y)*(wn-5*Br(Y)*wd)-Fs(Y)*wd,H)
    assert mr.is_zero() and mg.degree()<=2
    rows.append((g.degree(),'y gcd',mg.gcd(jg).degree(),mg.degree(),not DL.is_zero()))
 return sorted(rows)

o170=check(fields[170],23)
o289=check(fields[289],13)
print('170 cutoff',o170,flush=True);print('289 cutoff',o289,flush=True)
assert o170==[(d,'t gcd',0) for d in (4,49,117)]
assert o289==[(d,'y gcd',0,2,True) for d in (2,5,113,169)]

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


for zz,m in Dra.factor()[1]:
    pol=zv(zz);d=pol.degree()
    if d in (170,289):continue
    if not pol.count_roots(-s.oo,s.oo):continue
    z0=s.solve(pol.as_expr(),z)[0] if d==1 else s.CRootOf(pol.as_expr(),0)
    if z0 in (0,1,2):continue
    K=QQ if d==1 else QQ.algebraic_field(z0)
    Z=K.from_sympy(z0)
    gg=s.gcd(spec(a,1,K,Z),spec(M135,1,K,Z))
    opts,ff=vals(gg,K)
    assert ff==([(1,2)] if Z==3 else [(1,1)])
    assert len(opts)==len(ff)
    for R in opts:
        P0=3*Z**2-15*Z+20
        DD=lambda v:-(v*(Z-2)**2+Z**2-7*Z+12)/P0+(3+Z+R)/5
        QQ2=lambda v:-2*(3*Z**2-9*Z+4)*v*v+(9*Z**3-21*Z**2-8*Z+20)*v-18*Z**3+66*Z**2-60*Z
        assert not R or R in (K.one,2*K.one,Z) or not DD(R) or not QQ2(R)

print("exact old small fibres excluded",flush=True)
