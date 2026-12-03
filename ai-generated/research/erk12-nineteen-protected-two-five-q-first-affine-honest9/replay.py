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



R3=pri(fp(a2).resultant(fp(Zq),"x"))
print('R3 degree',R3.degrees(),flush=True)
cc=flint.fmpz_mpoly_ctx.get(("r","xi"),"lex")
R,Xi=cc.gens()
RR=3*R**2-15*R+20
Z1=R*(R-2)*(2*R-5)
zp=[Z1**j for j in range(35)]
rp=[RR**j for j in range(35)]
tp=[R**j for j in range(29)]
up=[Xi**j for j in range(11)]
Q0=cc.constant(0)
for (i,j,k,zero),v in R3.to_dict().items():
 assert not zero
 Q0+=int(v)*zp[i]*rp[34-i]*tp[j+10-k]*up[k]
Dxi=132*Xi**5-330*Xi**4+300*Xi**3-120*Xi**2+20*Xi-1
def pri2(f):
 co=reduce(gcd,(abs(int(c)) for c in f.to_dict().values()))
 return cc.from_dict({m:int(c)//co for m,c in f.to_dict().items()})
Q0=pri2(Q0)

assert Q0.degrees()==(109,10)
assert s.factor(Je.subs(Y,r)-r**3*(z*(3*r*r-15*r+20)-r*(r-2)*(2*r-5))/60)==0
Q1=pri2(Q0.resultant(Dxi,"xi"))
assert Q1.degrees()==(540,0)
import hashlib
def coef(f,i):
 a=[0]*(int(f.degrees()[i])+1)
 for m,v in f.to_dict().items():
  if all(k==0 for j,k in enumerate(m) if j!=i):a[m[i]]=int(v)
  else:raise ValueError(m)
 return a
fac=Q1.factor()[1]
fields={d:next(f for f,m in fac if f.degrees()[0]==d) for d in (13,41,164)}

rest=R**70*(R-2)**15*(R-4)**35*(2*R-5)**50*(3*R**2-14*R+20)**35*(2*R**3-15*R**2+40*R-40)**10
check_factor=pri2(rest*fields[13]**5*fields[41]*fields[164])
assert Q1 in (check_factor,-check_factor)
Zf=r*(r-2)*(2*r-5)/(3*r*r-15*r+20)
assert Zf.subs(r,s.Rational(5,2))==0 and Zf.subs(r,4)==3
assert D(r).subs({z:3,r:4})==0
assert s.factor((Zf-2)*(3*r*r-15*r+20))==2*r**3-15*r**2+40*r-40
aa=(P*(3+z+r)-5*(z*z-7*z+12))/(5*(z-2)**2)
G2=s.fraction(s.factor(Q.subs(Y,aa)))[0]
G2r=s.Poly(s.fraction(s.factor(G2.subs(z,Zf)))[0],r)
H13=s.Poly.from_list(coef(fields[13],0)[::-1],r)
assert s.rem(G2r,H13).is_zero
assert hashlib.sha256(','.join(map(str,coef(fields[41],0))).encode()).hexdigest()=='0321b77dd2e75827c2a66371750d9000fa9743717b803597c2594424923205e8'
assert hashlib.sha256(','.join(map(str,coef(fields[164],0))).encode()).hexdigest()=='51d86cd7ed99eddd1c3291627b50f2bb78325f4d95217ecf9001bfe765ca473b'
pks={k:f.to_dict() for k,f in dict(A=fp(a2),Zq=fp(Zq)).items()}
def check(f,prime):
 rp=flint.nmod_poly(coef(f,0),prime)
 if rp.degree()!=f.degrees()[0]:return ['r leader drop']
 _,ra=rp.factor()
 if not all(m==1 for _,m in ra):return ['r factors not simple']
 results=[]
 for g,_ in ra:
    gd=g.degree()
    FF=flint.fq_default_ctx(modulus=flint.fmpz_mod_poly_ctx(prime)(list(map(int,g.coeffs()))),var='r',fq_type='FQ_NMOD',check_modulus=False)
    CP=flint.fq_default_poly_ctx(FF)
    cv=lambda i:FF(int(i)%prime)
    R=FF.gen();zero=FF.zero();one=FF.one()
    Y=CP([zero,one])
    def powers(u,n):
      vv=[one]
      for _ in range(n):vv.append(vv[-1]*u)
      return vv
    P=3*R**2-15*R+20
    if (P*R).is_zero():results.append((gd,'z denominator'));continue
    Z=R*(R-2)*(2*R-5)/P
    rr=powers(R,109)
    co=[zero]*11
    for (i,j),vv in Q0.to_dict().items():co[j]+=cv(vv)*rr[i]
    xic=CP(co).gcd(CP(list(map(cv,(-1,20,-120,300,-330,132)))))
    if xic.degree()!=1:results.append((gd,'xi gcd',xic.degree()));continue
    T=-xic[0]/(R*xic[1])
    zz=powers(Z,8);tt=powers(T,5)
    def obs(k):
      f=pks[k]
      v=[zero]*(max(i[3] for i in f)+1)
      for i,t in f.items():
       v[i[3]]+=cv(t)*zz[i[0]]*rr[i[1]]*tt[i[2]]
      return CP(v)
    a,b=obs('A'),obs('Zq')
    if a.degree()!=2 and b.degree()!=3:
       results.append((gd,'x leader',a.degree(),b.degree()));continue
    xg=a.gcd(b)
    if xg.degree()!=1:results.append((gd,'x gcd',xg.degree()));continue
    X=-xg[0]/xg[1]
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
    assert Wr.is_zero() and not Wx.is_zero()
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

for d,places in [(41,(2,7,8,24)),(164,(2,2,2,2,4,6,10,20,46,70))]:
 out=check(fields[d],13)
 assert out==[(e,'y gcd',0,3,2,True) for e in places]
 print(d,out,flush=True)
print('all honest-nine scalar fibres excluded',flush=True)
