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




cc=flint.fmpz_mpoly_ctx.get(("z","x","xi"),"lex")
Z,X,Xi=cc.gens()
Rn=X*(10*X**3-12*(3+Z)*X**2+15*(2+3*Z)*X-40*Z)
Rd=12*X**3-15*(3+Z)*X**2+20*(2+3*Z)*X-60*Z
assert s.factor(B1.subs(Y,x)/Br.subs(Y,x) -
 x*(10*x**3-12*(3+z)*x*x+15*(2+3*z)*x-40*z)/(12*x**3-15*(3+z)*x*x+20*(2+3*z)*x-60*z))==0
Dxi=132*Xi**5-330*Xi**4+300*Xi**3-120*Xi**2+20*Xi-1
def pri2(f):
 co=reduce(gcd,(abs(int(c)) for c in f.to_dict().values()))
 return cc.from_dict({m:int(c)//co for m,c in f.to_dict().items()})
def uni(u):
 kk=int(u.degrees()[2]);ll=int(u.degrees()[1])
 return pri2(sum((int(pr)*Z**i*Rn**j*Rd**(ll-j)*Xi**k*X**(l+kk-k) for (i,j,k,l),pr in u.to_dict().items()),cc.constant(0)))
Aa=uni(fp(a2))
ff=uni(fp(fr))
assert Aa.degrees()==(12,18,0) and ff.degrees()==(8,21,5)
sf=pri2(ff.resultant(Dxi,'xi'))
assert sf.degrees()==(40,105,0)
An=next(f for f,m in Aa.factor()[1] if f.degrees()[0]>3)
S1=next(f for f,m in sf.factor()[1] if f.degrees()[:2]==(7,16))
S2=next(f for f,m in sf.factor()[1] if f.degrees()[:2]==(28,64))
projects=[pri2(An.resultant(k,"z")) for k in (S1,S2)]

assert [f.degrees() for f in projects]==[(0,189,0),(0,756,0)]
TX=Z*(3*X**2-15*X+20)-X*(X-2)*(2*X-5)
QX=-2*(3*Z**2-9*Z+4)*X**2+(9*Z**3-21*Z**2-8*Z+20)*X-18*Z**3+66*Z**2-60*Z
assert Rn-X*Rd==X*TX
chk=pri2(X*TX*QX*An)
assert Aa in (chk,-chk)
chk=pri2(X**10*TX**5*S1*S2)
assert sf in (chk,-chk)
import hashlib
def coef(f,ind):
 a=[0]*(int(f.degrees()[ind])+1)
 for m,v in f.to_dict().items():
  assert all(k==0 for j,k in enumerate(m) if j!=ind)
  a[m[ind]]=int(v)
 return a
H95=next(f for f,m in projects[0].factor()[1] if f.degrees()[1]==95)
H380=next(f for f,m in projects[1].factor()[1] if f.degrees()[1]==380)
fields={95:(H95,S1),380:(H380,S2)}

Xsmall=X**28*(X-2)**10*(X-4)*(2*X-5)*(3*X**2-14*X+20)*(5*X-8)**2*(2*X**2-8*X+9)**2
Xsmall*=(30*X**3-168*X**2+315*X-200)**2*(5*X**4-48*X**3+174*X**2-284*X+180)**2
Xsmall*=(5*X**2-18*X+15)**4*(6*X**4-60*X**3+225*X**2-360*X+200)**6
for a,bb in zip(projects,[pri2(Xsmall*H95),pri2(Xsmall**4*H380)]):
 assert a in (bb,-bb)
assert hashlib.sha256(','.join(map(str,coef(H95,1))).encode()).hexdigest()=='f0f63c65c080300c574861f6b524a3aeae7a4c11c197403d4769b451f17c98db'
assert hashlib.sha256(','.join(map(str,coef(H380,1))).encode()).hexdigest()=='8adf00898d78e938138a3363f1f73b26b80d045c6ad41299b19f5f950f03bd2f'
def check(f,Sn,prime):
 xp=flint.nmod_poly(coef(f,1),prime)
 if xp.degree()!=f.degrees()[1]:return ['x leader drop']
 _,ra=xp.factor()
 if not all(m==1 for _,m in ra):return ['x factors not simple']
 results=[]
 for g,_ in ra:
    gd=g.degree()
    FF=flint.fq_default_ctx(modulus=flint.fmpz_mod_poly_ctx(prime)(list(map(int,g.coeffs()))),var='x',fq_type='FQ_NMOD',check_modulus=False)
    CP=flint.fq_default_poly_ctx(FF)
    cv=lambda i:FF(int(i)%prime)
    X=FF.gen();zero=FF.zero();one=FF.one()
    Y=CP([zero,one])
    def powers(u,n):
      vv=[one]
      for _ in range(n):vv.append(vv[-1]*u)
      return vv
    xx=powers(X,105)
    if not X:results.append((gd,'zero x'));continue
    def obs(f,ind,Z=None):
      co=[zero]*(int(f.degrees()[ind])+1)
      zz=powers(Z,int(f.degrees()[0])) if Z is not None else None
      for (i,j,k),v in f.to_dict().items():
       c=cv(v)*xx[j]
       if zz is not None:c*=zz[i]
       co[(i,j,k)[ind]]+=c
      return CP(co)
    a,b=obs(An,0),obs(Sn,0)
    if a.degree()!=8 and b.degree()!=Sn.degrees()[0]:
       results.append((gd,'z leader',a.degree(),b.degree()));continue
    zg=a.gcd(b)
    if zg.degree()!=1:results.append((gd,'z gcd',zg.degree()));continue
    Z=-zg[0]/zg[1]
    den=12*X**3-15*(3+Z)*X**2+20*(2+3*Z)*X-60*Z
    if den.is_zero():results.append((gd,'r denominator'));continue
    R=X*(10*X**3-12*(3+Z)*X**2+15*(2+3*Z)*X-40*Z)/den
    xic=obs(ff,2,Z).gcd(CP(list(map(cv,(-1,20,-120,300,-330,132)))))
    if xic.degree()!=1:results.append((gd,'xi gcd',xic.degree()));continue
    T=-xic[0]/(X*xic[1])
    rows=results
    p=3*Z**2-15*Z+20
    if (Z*(Z-1)*(Z-2)*R*(R-1)*(R-2)*(R-Z)*X*(X-1)*(X-2)*(X-Z)*(X-R)*p).is_zero():
       rows.append((gd,'clock guard'));continue
    S=lambda v:-(v*(Z-2)**2+Z**2-7*Z+12)/p
    D=lambda v:S(v)+(3+Z+R)/cv(5)
    K=lambda v:v*(v-2)*(v-Z)
    Er=lambda v:(v-1)*K(v)
    E=lambda v:(v-R)*Er(v)
    Br=lambda v:v**5/cv(5)-(3+Z)*v**4/cv(4)+(2+3*Z)*v**3/cv(3)-Z*v*v
    B1=lambda v:v**6/cv(6)-(3+Z)*v**5/cv(5)+(2+3*Z)*v**4/cv(4)-2*Z*v**3/cv(3)
    Bs=lambda v:B1(v)+(5*S(v)+3+Z)*Br(v)
    D5=lambda v:132*v**5-330*v**4+300*v**3-120*v*v+20*v-1
    if (D(R)*D(X)).is_zero():rows.append((gd,'D guard'));continue
    Mr,Mx=-Bs(R)/D(R),-Bs(X)/D(X)
    if Mr.is_zero():rows.append((gd,'M guard'));continue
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
    assert Wx.is_zero() and not Wr.is_zero()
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


    La=lambda q:D5(2*T)+(q-2)*(8*D5(Z*T)/(Z**2*p)-D5(2*T))/(Z-2)
    wd=3*La(Y);wn=-2*Y*D5(T*Y)
    mg,mr=divmod(Psi(Y)*(wn-5*Br(Y)*wd)-Fs(Y)*wd,H)
    assert mr.is_zero()
    if jg.degree()!=3 and mg.degree()!=2:
       results.append((gd,'y leader',jg.degree(),mg.degree()));continue
    results.append((gd,'y gcd',jg.gcd(mg).degree(),jg.degree(),mg.degree(),not DL.is_zero()))

 return sorted(results)

for deg,prime,places in [(95,13,(7,13,29,46)),(380,19,(4,8,16,16,32,48,256))]:
 checks=check(*fields[deg],prime)
 assert checks==[(d,'y gcd',0,3,2,True) for d in places]
 print(deg,prime,checks,flush=True)

from sympy import QQ
def pvar(g):
 c=[0]*(int(g.degrees()[1])+1)
 for (i,j,k),v in g.to_dict().items():
  assert i==k==0
  c[j]=int(v)
 return s.Poly.from_list(c[::-1],x,domain=QQ)
def obs(f,ind,K,X0,Z0=None):
 a=[K.zero]*(int(f.degrees()[ind])+1)
 powers=[K.one]
 for _ in range(int(f.degrees()[1])):powers.append(powers[-1]*X0)
 nz=[K.one]
 if Z0 is not None:
  for _ in range(int(f.degrees()[0])):nz.append(nz[-1]*Z0)
 for m,v in f.to_dict().items():
  cc=K(int(v))*powers[m[1]]
  if Z0 is not None:cc*=nz[m[0]]
  a[m[ind]]+=cc
 return s.Poly.from_list(a[::-1],(z,x,s.Symbol('xi'))[ind],domain=K)

guards={
    "z clock":Z*(Z-1)*(Z-2)*(Z-X),
    "r clock/tap denom":Rn*(Rn-Rd)*(Rn-2*Rd)*(Rn-Z*Rd)*(Rn-X*Rd)*Rd,
}
for i,(pr,Sp) in enumerate(zip(projects,(S1,S2)),1):
 for px,mm in pr.factor()[1]:
    q=pvar(px);d=q.degree()
    if d>20:continue
    if not q.count_roots(-s.oo,s.oo):
       print(i,q.as_expr(),'nonreal',flush=True);continue
    x0=s.solve(q.as_expr(),x)[0] if d==1 else s.CRootOf(q.as_expr(),0)
    if x0 in (0,1,2):continue
    K=QQ if d==1 else QQ.algebraic_field(x0)
    X0=K.from_sympy(x0)
    gg=s.gcd(obs(An,0,K,X0),obs(Sp,0,K,X0))
    assert not gg.is_zero
    steps=[]
    for name,f in guards.items():
       g=s.gcd(gg,obs(f,0,K,X0))
       while g.degree()>0:
          steps.append((name,g.degree()))
          gg=gg.exquo(g)
          g=s.gcd(gg,obs(f,0,K,X0))
    assert gg.degree()==0
    print('small guard',i,d,str(q.as_expr()),steps,flush=True)

print("both real small-fibre lists excluded",flush=True)
