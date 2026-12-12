#!/usr/bin/env python3
# Exact paired-frame original row reduction, scale projection, and physical tenth.

import sympy as s
from sympy import Rational as R
from itertools import permutations
x,v,S,z=s.symbols('x v S z')
f=lambda q:q*q*(2-q)
w=lambda q:q*q*(q-1)*(3*q-7)/3
bb=lambda q,u:[q,q*q,q**3,u,q**4+(q-1)*u/5]
gg=lambda q,u:[(q*q-u)/2,(q**3-u)/3,(q**4+(q-2)*u)/4,(1-q)*u,(q**5+u*(q*q+q-3))/5]
pts=[(1,1),(2,-4),(2,0),(S,f(S)),(S,0)]
W0=s.cancel(5*(gg(x,v)[-1]-((S+3)*gg(x,v)[2]-(2+3*S)*gg(x,v)[1]+2*S*gg(x,v)[0])))

H=[0,0,-R(4,3),w(S),-S**3*(3*S*S-15*S+20)/12]
for (xi,vi),hi in zip(pts,H):assert s.cancel(W0.subs({x:xi,v:vi})-hi)==0
cs=[]
for slope2,slopeD,payD,p2,pS in [(0,0,1,32,S**5),(4,S+2,1,0,0),(-R(1,3),-(S+3)/4,0,-R(4,3),H[-1])]:
 zer=slope2-slopeD
 pf=s.Poly(s.cancel(s.interpolate([(0,0),(1,payD-zer-5*slopeD),(2,p2-80*slopeD),(S,pS-5*slopeD*S**4)],x)),x)
 cs.append([pf.nth(1),pf.nth(2),pf.nth(3),zer,5*slopeD])
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
I=[s.cancel(dot(row,gg(x,v)))for row in cs]
sf=[x**6/6,0,0]
Lv=[];Pv=[];AA=[];BB=[]
for i in range(3):
 l0=[-1,3,0][i]
 ls=s.cancel((I[i].subs({x:S,v:0})-s.sympify(sf[i]).subs(x,S))/H[-1])
 L=s.cancel(l0+(ls-l0)*(x-2)/(S-2));Lv.append(L)
 vals=[s.cancel((I[i].subs({x:a,v:b})-s.sympify(sf[i]).subs(x,a)-w0*L.subs(x,a))/b)
       for a,b,w0 in ((s.Integer(1),1,0),(s.Integer(2),-4,0),(S,f(S),w(S)))]
 Pd=s.cancel(s.interpolate(list(zip([1,2,S],vals)),x));Pv.append(Pd)
 C=s.cancel(I[i]-sf[i]-W0*L-v*Pd)
 AA.append(s.cancel(C.subs(v,0)));BB.append(s.cancel(C.diff(v)))

from sympy import factor,cancel,Poly,resultant
T2=3*S*S-15*S+20
drv=[-10*S,5*(2+3*S),-5*(S+3),0,5]
DD=cancel((x-1)*v-dot(drv,bb(x,v)))
J=(x-1)*(x-2)*(x-S)
assert cancel(DD+5*x*J)==0
TS=[x**5,x*x*v,W0]
E=[];sf0=[]
for i in range(3):
 r=cancel(TS[i]-dot(cs[i],bb(x,v))-Lv[i]*DD)
 E.append(r)
aa=[cancel(a/(x*x*(x-2)*(x-S)))for a in AA[:2]]
bb1=[cancel(b/((x-2)*(x-S)))for b in BB[:2]]

assert cancel(DD+5*x*J)==0
assert cancel(s.resultant(aa[0],aa[1],x)+S*(S-2)**2/(144*T2))==0
from sympy import factor,cancel,Poly,resultant,QQ,div
from flint import fmpz_mpoly_ctx, fmpz_poly
t=s.symbols('t')
d5=lambda q:132*q**5-330*q**4+300*q**3-120*q*q+20*q-1
A=d5(2*t); B=d5(t); T2=3*S*S-15*S+20
F=16*d5(t*S)-A*S**3*T2
L=Poly(F,S,t,domain=QQ).exquo(Poly(S-2,S,t,domain=QQ)).as_expr()
assert Poly(L,S,t).degree_list()==(4,5)
P0,rem=div(-16*d5(t*x)-12*A*W0.subs(v,0),(x-2)*(x-S),x)
assert cancel(rem+(x-2)*L)==0


from hashlib import sha256
sigmaN=(15*S-7)*A-16*B
SS=7*A+16*B
LPoly=Poly(L,S)
Z0=Poly(sum(LPoly.nth(i)*SS**i*(15*A)**(4-i)for i in range(5)),t)
K=(x-2)*(x-S); J=(x-1)*K
theta=sigmaN/(S-1)
def truequo(vv,den):
 n0,d0=cancel(vv).as_numer_denom()
 assert not d0.has(x)
 q,rr=div(n0,den,x)
 assert Poly(rr,S,t,x,domain=QQ).rem(Poly(L,S,t,x,domain=QQ)).is_zero
 return cancel(q/d0)
CG=[P0]+[truequo(theta*AA[i]+P0*BB[i],J)for i in range(2)]
R0=x*x*(2-x)+2*x*(x-1)*(x-S)/(S-2)
R1=-(3*S-7)*x*(x-1)*(x-2)/(2*(S-2)**2)
assert cancel(R0.subs(x,2)+4)==0
U=truequo(P0*P0-P0*theta*R0,x-1)
V=truequo(P0*theta*R1-3*x*(theta**2*W0.subs(v,0)+theta*P0*W0.diff(v))/2,x-1)
ctx=fmpz_mpoly_ctx.get(('S','t'),'lex')
def mm(k0):
 return ctx.from_dict({m:int(c)for m,c in Poly(k0,S,t,domain=QQ).terms()})
def coeffs(zz):
 a,b=cancel(zz).as_numer_denom()
 b=s.factor(b)
 assert not b.has(x)
 ai=Poly(a,x)
 return [mm(ai.nth(i))for i in range(ai.degree()+1)],b
pCs=[];pDen=[]
for zz in [*CG,U,V]:
 a,b=coeffs(zz);pCs.append(a);pDen.append(b)
zero=ctx.from_dict({})
for i in range(3):
 while len(pCs[i])<4:pCs[i].append(zero)
def Det(a):
 return a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])-a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])+a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0])
r=[(-1)**i*Det([[v0[j]for j in range(4)if i!=j]for v0 in pCs[:3]])for i in range(4)]
def dg(v):return tuple(v.degrees()) if not v.is_zero() else (-1,-1)
def withg(seq):
 from functools import reduce
 return reduce(lambda g,h:g.gcd(h),seq)
rrg=withg(r)

one=ctx.from_dict({(0,0):1})
def convert(f0):
 a,b=cancel(f0).as_numer_denom()
 a0=Poly(a,S,t,domain=QQ).clear_denoms(convert=True)[1].primitive()[1]
 return ctx.from_dict({m:int(c)for m,c in a0.terms()})
def tf(m0):
 o=m0.to_dict(); assert all(i==0 for i,j in o)
 d=max((j for i,j in o),default=-1)
 return fmpz_poly([o.get((0,j),0) for j in range(d+1)])
rr=[divmod(a,rrg)[0]for a in r]
assert all(divmod(a,rrg)[1].is_zero() for a in r)
qrr,err=divmod(rrg,convert(sigmaN*T2));assert err.is_zero() and tuple(qrr.degrees())==(0,0)
pl=convert(L)
rankq=[tf(a.resultant(pl,'S')) for a in rr]
from functools import reduce
rankg=reduce(lambda a,b:a.gcd(b),rankq)
a,b,c,d=rr
DEL=b*b-a*c; SN=b*c-a*d; PN=c*c-b*d
H=[one,SN]
for i in range(2,5):H.append(SN*H[-1]-PN*DEL*H[-2])
cu,cv=pCs[3:5]
condition=sum(((cu[i]*cv[j]-cu[j]*cv[i])*PN**j*DEL**(5-i)*H[i-j-1]
              for i in range(1,6)for j in range(i)),zero)
fct=condition.factor()
assert sorted((dg(g),m)for g,m in fct[1])==[((1,0),1),((1,5),1),((61,95),1)]
Cbig=[g for g,m in fct[1] if dg(g)==(61,95)][0]
q0,qm=divmod(condition,convert((S-2)*sigmaN)*Cbig)
assert qm.is_zero() and dg(q0)==(0,0)
FG=tf(Cbig.resultant(pl,'S'))
assert FG.degree()==470
Fs=[g for g,m in FG.factor()[1] if g.degree()>1]
from hashlib import sha256
sy=convert(S)
# All these results are existential in the harmonic/paired clock S until good-place alignment.
gee=pCs[0]
g0=gee[0]*DEL*DEL-gee[2]*PN*DEL-gee[3]*SN*PN
g1=gee[1]*DEL*DEL+gee[2]*SN*DEL+gee[3]*(SN*SN-PN*DEL)
gp=DEL*g0*g0+SN*g0*g1+PN*g1*g1


from flint import fmpz_mod_poly_ctx
def ev(pp,tt,P):
 ctx=fmpz_mod_poly_ctx(pp)
 a=[0]*(P.degrees()[0]+1)
 for (sd,td),c in P.to_dict().items():a[sd]+=int(c)*pow(tt,td,pp)
 return ctx(a)
zero20=[f for f,m in Z0.factor_list()[1] if f.degree()==20][0]
assert tf(convert(sigmaN).resultant(pl,'S')).gcd([g for g in Fs if g.degree()==20][0]).degree()==20
assert fmpz_poly([int(zero20.nth(j))for j in range(21)]).gcd([g for g in Fs if g.degree()==20][0]).degree()==20

from flint import fmpz_mod_poly_ctx
from itertools import permutations,combinations
from collections import Counter
iv=lambda a:pow(int(a)%P,-1,P); n=lambda a:int(a)%P
f=lambda x:x*x*(2-x)
wh=lambda x:x*x*(x-1)*(3*x-7)*iv(3)
def beta(x,v):return [x,x*x,x**3,v,x**4+(x-1)*v*iv(5)]
def gg(x,v):return [(x*x-v)*iv(2),(x**3-v)*iv(3),(x**4+(x-2)*v)*iv(4),(1-x)*v,(x**5+v*(x*x+x-3))*iv(5)]
def lag(nodes,vals):
 v=zero
 for a,z in zip(nodes,vals):
  p=C(z)
  for u in nodes:
   if u!=a:p=p*(X-u)*iv(a-u)
  v+=p
 return v
def setup(S):
 J=(X-1)*(X-2)*(X-S)
 ps=[(1,1),(2,-4),(2,0),(S,n(f(S))),(S,0)]
 hh=[0,0,n(-4*iv(3)),n(wh(S)),n(-S**3*(3*S*S-15*S+20)*iv(12))]
 bs=[beta(*p)for p in ps]
 M=[[n(b[i]) for b in bs]+[int(i==j)for j in range(5)]for i in range(5)]
 for i in range(5):
  k=next(k for k in range(i,5)if M[k][i]); M[i],M[k]=M[k],M[i]
  M[i]=[n(a*iv(M[i][i]))for a in M[i]]
  for k in range(5):
   if k!=i:M[k]=[n(a-M[k][i]*b)for a,b in zip(M[k],M[i])]
 M=[row[5:] for row in M]
 interp=lambda L:[n(sum(L[i]*M[i][j]for i in range(5)))for j in range(5)]
 dot=lambda a,b:sum(u*v for u,v in zip(a,b))
 dp=interp([(a-1)*b for a,b in ps])
 W=lambda x,v:dot(dp,gg(x,v))
 ev=lambda A,x: A(x) if isinstance(A,type(X)) else n(A)
 assert all(n(W(*p))==w for p,w in zip(ps,hh))
 co=[interp([a**5 for a,b in ps]),interp([a*a*b for a,b in ps]),interp(hh)]
 sf=[lambda x:x**6*iv(6),lambda x:0*x,lambda x:0*x]
 F=[lambda x,v:x**5,lambda x,v:x*x*v,W]
 Lv=[]; Pv=[]; A=[]; B=[]
 for i in range(3):
  I=lambda x,v:dot(co[i],gg(x,v))
  L0=[-1,3,0][i];LS=n((I(S,0)-sf[i](S))*iv(hh[-1]))
  L=L0+(LS-L0)*(X-2)*iv(S-2)
  m=[1,2,S]; av=[1,-4,n(f(S))]; wv=[hh[0],hh[1],hh[3]]
  V=lag(m,[n((I(a,b)-sf[i](a)-L(a)*w0)*iv(b))for a,b,w0 in zip(m,av,wv)])
  cs=lambda x,v:I(x,v)-sf[i](x)-W(x,v)*L-v*V
  a=cs(X,0);b=cs(X,1)-a
  A.append(a);B.append(b);Lv.append(L);Pv.append(V)
 assert 6*A[0]+A[1]-A[2]==0 and 6*B[0]+B[1]-B[2]==J
 R0=lag([0,1,2,S],[0,1,-4,n(f(S))])
 R1=lag([0,1,2,S],[0,0,0,n(3*S*wh(S)*iv(2*f(S)))])
 Delta=lambda x,v:(x-1)*v-dot(dp,beta(x,v))
 def E(i,x,v,z): return F[i](x,v)-dot(co[i],beta(x,v))-ev(Lv[i],z)*Delta(x,v)
 return J,W,Lv,Pv,A,B,R0,R1,Delta,E,co

from flint import fq_default_ctx, fq_default_poly_ctx
from functools import reduce
from math import lcm
def det(m):
 return sum(((-1)**sum(p[i]>p[j]for i in range(len(p))for j in range(i+1,len(p))) *
  reduce(lambda a,b:a*b,(m[i][j]for i,j in enumerate(p)),Z(1))
             for p in permutations(range(len(m)))),zero)

def reduce_rows(rows):
 n=0
 for i in range(3):
  indices=[l for l in range(n,4) if rows[l][i]!=0]
  if not indices:continue
  l=indices[0];rows[l],rows[n]=rows[n],rows[l]
  u=rows[n][i];rows[n]=[q/u for q in rows[n]]
  for h in range(4):
   if h!=n:
    q=rows[h][i];rows[h]=[a-q*b for a,b in zip(rows[h],rows[n])]
  n+=1
 return n,rows


def tenth(pp,tt,S0,TY):
 global P,C,Z,X,zero
 P=pp;C=fmpz_mod_poly_ctx(pp);Z=C;X=C.gen();zero=C(0)
 D5=C([-1,20,-120,300,-330,132]);aa=n(D5(2*tt));bb=n(D5(tt))
 rrho=n((16*bb-5*aa)*iv(3*aa));kap=n((S0-rrho)*iv(4*(S0-1)))
 sig=n(1+kap);assert sig!=0
 m=iv(3)+(X-2)*(aa+4*bb)*iv(3*aa)+kap*(X-1)*(X-2)
 PP=-4*D5.compose(tt*X)*iv(3*aa)
 J,W,L,Pv,AA,BB,R0,R1,De,E,co=setup(S0)
 K=(X-2)*(X-S0)
 assert m+W(X,1)-W(X,0)==sig*K
 NN,rm=divmod(PP-W(X,0),K);assert rm==0
 ex=lcm(*(f.degree()for f,m in TY.factor()[1]))
 Fq=fq_default_ctx(pp,ex,var='u');Zq=fq_default_poly_ctx(Fq);Y=Zq.gen()
 lf=lambda P: Zq([Fq(int(P[i]))for i in range(P.degree()+1)])
 yy,zz=[r for r,m in lf(TY).roots()if m==1]
 if any(lf(J)(x)==0 or x==0 for x in (yy,zz)):return 'bad late clock'
 G=lf(NN)*Fq(iv(sig))
 vy,vz=G(yy),G(zz)
 if vy==0 or vz==0:return 'bad old head'
 Wo,Wv=lf(W(X,0)),lf(W(X,1)-W(X,0))
 Wfun=lambda x,v:Wo(x)+v*Wv(x)
 wy,wz=Wfun(yy,vy),Wfun(zz,vz)
 assert wy==lf(PP)(yy)-lf(m)(yy)*vy and wz==lf(PP)(zz)-lf(m)(zz)*vz
 dy,dz=[-5*x*lf(J)(x)for x in (yy,zz)]
 assert dy!=0 and dz!=0
 VY=vy*lf(R1)(yy)-3*yy*wy/2;VZ=vz*lf(R1)(zz)-3*zz*wz/2
 UY=vy*vy-vy*lf(R0)(yy);UZ=vz*vz-vz*lf(R0)(zz)
 if VY==0 and VZ==0:return 'bad square rank'
 k=UY/VY if VY!=0 else UZ/VZ
 if not (UY==k*VY and UZ==k*VZ):return 'early square incompatible'
 R,q=lf(R0)+k*lf(R1),-3*k*Y/2
 def fvec(x,v):
  return (x,x*x,x**3,v,x**4+(x-1)*v/5)
 def Ei0(i,x,v,w):
  return (x**5,x*x*v,w)[i]-sum((Fq(int(a))*b for a,b in zip(co[i],fvec(x,v))),Fq(0))
 D10=[];H10=[];zerorows=[]
 for i in range(3):
  ell=(lf(AA[i])(yy)+vy*lf(BB[i])(yy))/(vy*lf(J)(yy))
  if (lf(AA[i])(zz)+vz*lf(BB[i])(zz))!=ell*vz*lf(J)(zz):return ('early slope incompatible',i)
  ye,ze=Ei0(i,yy,vy,wy),Ei0(i,zz,vz,wz)
  zi=(Y-zz)/(yy-zz)*ye/dy+(Y-yy)/(zz-yy)*ze/dz-lf(L[i])
  re0=ye-lf(L[i])(Fq(0))*dy;re1=ze-lf(L[i])(Fq(0))*dz
  zerorows.append((re0,re1))
  aa,rm=divmod(lf(AA[i]),lf(K));bb,rm2=divmod(lf(BB[i])-ell*lf(J),lf(K))
  assert rm==0 and rm2==0 and aa.degree()<=4 and bb.degree()<=1
  D10.append(bb-Fq(sig)*zi)
  H10.append(-aa-zi*lf(NN))
 if not any(a*d-b*c!=0 for (a,b),(c,d) in combinations(zerorows,2)):
  return 'origin donor rank'
 if not all(lf(a)(Fq(0))==0 for a in AA):return 'origin A'
 if not all(any(D(x)!=0 for D in D10) for x in (Fq(1),yy,zz)):return 'old repeat rank'
 B210=D10[0]*H10[1]-D10[1]*H10[0]
 RR,rem=divmod(B210,(Y-1)*lf(TY));assert rem==0
 if RR.degree()!=2:return ('tenth degree drop',RR.degree())
 cleared=[h*h-h*d*R-q*d*(lf(PP)*d-lf(m)*h) for d,h in zip(D10,H10)]
 test=RR
 for U12 in cleared:test=test.gcd(U12)
 return ('success' if test.degree()==0 else 'tenth survivor',S0,str(TY),ex,str(RR.monic()),str(test),str(k))

def zero_check(p,tt):
 global P,C,Z,X,zero
 P=p;C=fmpz_mod_poly_ctx(p);Z=C;X=C.gen();zero=C(0)
 D5=C([-1,20,-120,300,-330,132]);aa=n(D5(2*tt));bb=n(D5(tt))
 if aa==0 or tt==0:return None
 S0=n((7*aa+16*bb)*iv(15*aa))
 if S0 in (0,1,2) or (3*S0*S0-15*S0+20)%p==0:return None
 J0,W,L0,Pv,A0,B0,R0,R1,Delta0,E0,co=setup(S0)
 assert any(B0[i](1)!=0 for i in range(3))
 m=iv(3)+(X-2)*(aa+4*bb)*iv(3*aa)-(X-1)*(X-2)
 PP=-4*D5.compose(tt*X)*iv(3*aa)
 K0=(X-2)*(X-S0)
 N0,rm=divmod(PP-W(X,0),K0)
 if rm!=0 or m+W(X,1)-W(X,0)!=0:return None
 Q0,rm=divmod(N0,X-1)
 if rm!=0 or Q0.degree()!=2:return None
 if Q0.gcd(Q0.derivative()).degree()!=0 or any(Q0(j)==0 for j in (0,1,2,S0)):return None
 ex=lcm(*(a.degree()for a,m in Q0.factor()[1]))
 Fq=fq_default_ctx(p,ex,var='u'); Zq=fq_default_poly_ctx(Fq)
 lf=lambda P: Zq([Fq(int(P[i]))for i in range(P.degree()+1)])
 roots=[a for a,m in lf(Q0).roots()if m==1]
 assert len(roots)==2
 y,z=roots
 u,v,w=[],[],[]
 for i in range(2):
  Yj,Zj=lf(J0)(y),lf(J0)(z)
  u.append(lf(A0[i])(y)/Yj)
  v.append(-lf(A0[i])(z)/Zj)
  w.append(lf(B0[i])(z)/Zj-lf(B0[i])(y)/Yj)
 D=u[0]*v[1]-u[1]*v[0]
 if D==0:return None
 ny,nz=(w[0]*v[1]-w[1]*v[0])/D,(u[0]*w[1]-u[1]*w[0])/D
 if ny==0 or nz==0:return None
 vy,vz=1/ny,1/nz
 W0=lf(W(X,0));Wv=lf(W(X,1)-W(X,0))
 def sqrows(y,v):
  wy=W0(y)+Wv(y)*v
  return v*v-v*lf(R0)(y),v*lf(R1)(y)-Fq(3)*y*wy/2
 l,m=sqrows(y,vy);n0,o=sqrows(z,vz)
 ans=l*o-m*n0
 if ans==0:return None
 return (S0,ex,str(Q0),str(ans))


from hashlib import sha256
finger=lambda g:sha256(','.join(str(v)for v in g.coeffs()).encode()).hexdigest()
fields={finger(g)[:12]:g for g in Fs}
assert sorted((g.degree(),m) for g,m in FG.factor()[1])==[(1,11),(5,10),(5,41),(20,3),(52,1),(92,1)]
assert sorted(fields)==['3bac9a4848c6','46be04b4435d','798bc3bbfd8a','7ddfe3cc707e','c1b44c30a585']
F5=fields['3bac9a4848c6'];G5=fields['46be04b4435d'];F20=fields['7ddfe3cc707e']
F52=fields['c1b44c30a585'];F92=fields['798bc3bbfd8a']
assert rankg/rankg.content() in (F5*G5**3,-F5*G5**3)
ft=lambda p:fmpz_poly([int(p.nth(j))for j in range(p.degree()+1)])
assert ft(Poly(A-2*B,t))==-F5 or ft(Poly(A-2*B,t))==F5
assert ft(Poly(A-704*t**5,t))==G5
assert sorted((f.degree(),n)for f,n in Z0.factor_list()[1])==[(5,1),(20,1)]
assert ft(Z0)/ft(Z0).content() in (F5*F20,-F5*F20)
print('active paired distinct: exact rank-loss gcd quintics only and square projection degree 470')
print('candidate field degree/hash prefixes:',sorted((g.degree(),finger(g)[:12])for g in fields.values()))

def good(ff,p,t0):
 C=fmpz_mod_poly_ctx(p);r=C(ff.coeffs())
 assert ff.degree()==r.degree() and r(t0)==0 and r.derivative()(t0)!=0
 assert t0%p!=0 and int(A.subs(t,t0))%p!=0
 return C
C=good(F20,17,16)
assert zero_check(17,16)==(13,2,'2*x^2 + 10','12*u + 11')
print('zero old pivot: degree-20 field excluded at (17,16); original reciprocal-head solve and two active squares')

for gf,p,t0,root in [(F5,17,1,True),(G5,23,5,False)]:
 C=good(gf,p,t0)
 ll=ev(p,t0,pl)
 if root:
  assert Poly(L.subs(S,1),t,domain=QQ).rem(Poly(A-2*B,t,domain=QQ)).is_zero
  ll,rm=divmod(ll,C.gen()-1);assert rm==0
 else:
  assert Poly(Poly(L,S).nth(4),t,domain=QQ).rem(Poly(A-704*t**5,t,domain=QQ)).is_zero
 assert ll.degree()==3 and ll.gcd(ev(p,t0,Cbig)).degree()==0
 mm=ll
 for r in rr:mm=mm.gcd(ev(p,t0,r))
 assert mm.degree()==0
print('both quintics: genuine S-deflation excludes cofactor failure and nonzero-pivot square projection')
for gf,p,t0,S0,gate,label in [(F20,19,9,13,convert(sigmaN),'sigma zero'),(F52,37,3,4,gp,'base head zero')]:
 C=good(gf,p,t0)
 rr0=tf(gate.resultant(pl,'S'))
 assert divmod(rr0,gf)[1]==0
 ll=ev(p,t0,pl)
 assert ll.degree()==4 and ll.gcd(ll.derivative()).degree()==0
 assert ll.gcd(ev(p,t0,Cbig))==ll.gcd(ev(p,t0,gate))==C.gen()-S0
 print('exact simple-lift alignment',gf.degree(),(p,t0),S0,label)
C=good(F92,17,11)
ll=ev(17,11,pl); assert ll.degree()==4 and ll.gcd(ev(17,11,Cbig))==C.gen()-4
dd=ev(17,11,DEL)(4);assert dd!=0
TY=C.gen()**2-ev(17,11,SN)(4)/dd*C.gen()+ev(17,11,PN)(4)/dd
assert TY==C.gen()**2+C.gen()+16 and TY.is_irreducible()
res=tenth(17,11,4,TY)
assert res==('success',4,'x^2 + x + 16',2,'x^2 + 4*x + 10','1','9')
print('degree92: (17,11), S=4; true tenth quadratic and three cleared active squares have constant common gcd')
print('complete active paired 6/7 branch for the genuinely cubic X-divisible marker')
