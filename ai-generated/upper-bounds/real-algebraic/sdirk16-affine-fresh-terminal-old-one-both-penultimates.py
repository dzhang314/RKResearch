#!/usr/bin/env python3
"""Regular affine fresh terminal and old second 1, both old penultimates."""
assert __debug__
from sympy import Symbol, Poly, Rational, QQ, interpolate, expand, cancel, integrate, invert
a,x=Symbol('a'),Symbol('X')
b=2*a-1
D=a**3-7*a*a+10*a-2;S=a*a-4*a+2;e=4*a**3-24*a*a+39*a-17;h=3*a-5;H0=(a-3)*(a-2)**2*(a-1)**3
K=-1+2*x-x*x/2-h*(x-1)*(x-a)/D
J=lambda f:integrate(f,x)
p=Poly(K,x);j=2*p.nth(2)/3-1
C=1+p.nth(1)+j+j*(x-1)/(2*K.subs(x,a))+2*p.nth(2)*x/3
Gamma=H0/(3*S*D**2)
Cn=cancel(3*S*D*C);Kn=cancel(2*D*K)
Q=(x-1)*(x-a)*(x-b)
Cs=(a-3)*(4*a*a-7*a+1)
AZ=3*D-(x+1)*Cs
PX=h*(x*x-2*(a+1)*x)+4*a**3-18*a*a+26*a-12
h0=cancel(12*D*e*(2*J(x*K).subs(x,1)-1)+4*e*Cs*x)
Hp=Poly(expand(AZ*PX+h0),x,a)
Gs=[]
for i in range(5):
 R=x**i
 F=interpolate([(z,cancel(R.subs(x,z)/K.subs(x,z)))for z in (Rational(1),a,b)],x)
 U=cancel((K*F-R)/Q)
 BB=Poly(cancel(2*H0*e/D*(C*U/Gamma-F)),x)
 GG=Poly(cancel((AZ*(h*BB.as_expr()-BB.nth(2)*PX)+12*h*H0*e*R.subs(x,1)-BB.nth(2)*h0)/e),x,a)
 Gs.append(GG)
Fnn=expand(J(Kn)-Kn)
Pa=Poly(cancel((Cn-3*Fnn)/(x-a)),x,a)


Pb=Poly(cancel((e*Cn-3*D*Fnn)/(x-b)),x,a)
assert cancel(Kn.subs(x,a)+D*S)==0 and cancel(Kn.subs(x,b)+S*e)==0
assert expand(Cn*Kn-2*H0*Q+3*S*D*Fnn)==0
Y,T=Symbol('Y'),Symbol('T')
m=tuple(Symbol('m'+str(i))for i in range(8))
def fm(P,j=0):
 return sum(c*m[i+j]for (i,),c in Poly(P,x).terms())
q0,q1,q2,q3=[fm(Q,j)for j in range(4)]
L0=x*(q2-T*q1)-(q3-T*q2)
B0=q2-T*q1+x*(T*q0-q1)
HH=Hp.as_expr().subs(x,Y)
GG=[g.as_expr().subs(x,Y)for g in Gs]
assert [max(j for ((i,j),c)in Hp.terms()if i==k)for k in range(4)]==[6,6,5,4]
assert [max(j for G in Gs for ((i,j),c)in G.terms()if i==k)for k in range(3)]==[9,9,8]
assert Poly(HH,a).nth(6)==48*(Y-1)
assert -Poly(HH,a).nth(5).subs(Y,1)/48==Rational(-1,2)
for G in GG:
 GP=Poly(G,a)
 assert GP.nth(9).subs(Y,1)==0
 assert expand(GP.nth(8).subs(Y,1)-GP.nth(9).diff(Y).subs(Y,1)/2)==0
def coeffs(P,d,rev=False):
 C=[Poly(Poly(P,Y).nth(j),a,domain=QQ)for j in range(d+1)]
 return C[::-1]if rev else C
def evma(A,x,M):
 out=Poly(0,a,domain=QQ)
 for c in reversed(A):
  out=(out*x+c).rem(M)
 return out
def hensel(A,z0,B,N):
 y=Poly(z0,a,domain=QQ)
 assert evma(A,y,B).is_zero
 deriv=[i*c for i,c in enumerate(A)if i]
 for j in (2,4,8):
  M=B**j
  dy=evma(deriv,y,M)
  iv=invert(dy,M)
  y=(y-evma(A,y,M)*iv).rem(M)
  assert evma(A,y,M).is_zero
  if j>=N:break
 return y
def order(pol,B,N):
 o=0
 while o<N:
  pol,r=pol.div(B)
  if not r.is_zero:break
  o+=1
 return o


guards=[]
for pp,z0,rev,gord,eord in ((a-1,3,False,3,3),(a-2,2,False,2,2),(a-3,1,False,2,2),
                           (a-3,0,True,2,0),(4*a*a-7*a+1,1,False,1,1),(4*a*a-7*a+1,0,True,2,0)):
 prime=Poly(pp,a,domain=QQ);A=coeffs(HH,3,rev)
 assert any(not c.rem(prime).is_zero for c in A)
 v=hensel(A,z0,prime,4);M=prime**4
 assert min(order(evma(coeffs(g,2,rev),v,M),prime,4)for g in GG)==gord
 guards.append((prime,v,M,rev,eord))

slots=[(a,(x-1)*(x-b),Pa,Fnn,7),(b,(x-1)*(x-a),Pb,D*Fnn,10)]
for tau,Qp,Np,Nf,cap in slots:
 f=Qp*((x-Y)*Np.as_expr().subs(x,Y)*(L0+Y*B0)-3*Nf.subs(x,Y)*(L0+(tau+Y-x)*B0))
 E=expand(fm((x-T)*(J(f)-f)))
 rr=Poly(E,Y,a)
 assert rr.degree(Y)==2 and rr.degree(a)==cap
 Em=[Poly(c,Y,a,domain=QQ).as_expr()for c in Poly(E,T,*m).coeffs()]
 for prime,v,M,rev,eord in guards:
  assert min(order(evma(coeffs(c,2,rev),v,M),prime,4)for c in Em)==eord

# At e=0, the two simple PX roots are actual H roots, and E_b vanishes
# on them because its first multiplier Pb is proportional to PX modulo e.
ep=Poly(e,a,domain=QQ)
assert ep.is_irreducible
co=[c.rem(ep)for c in coeffs(PX.subs(x,Y),2)]
n0=[c.rem(ep)for c in coeffs(Pb.as_expr().subs(x,Y),2)]
k=(n0[-1]*invert(co[-1],ep)).rem(ep)
assert all((n-k*c).rem(ep).is_zero for n,c in zip(n0,co))
assert (co[1]**2-4*co[2]*co[0]).gcd(ep).degree()==0
az=[c.rem(ep)for c in coeffs(AZ.subs(x,Y),1)]
yb=(-az[0]*invert(az[1],ep)).rem(ep)
assert evma(co,yb,ep).gcd(ep).degree()==0
assert all((v-w).rem(ep).is_zero for v,w in zip(coeffs(HH,3),coeffs(AZ.subs(x,Y)*PX.subs(x,Y),3)))
print("Shared six exact Hensel guards, e-root pair, and both infinity degree caps checked.",flush=True)

from pathlib import Path
from runpy import run_path
path=Path(__file__).resolve().parent
provider=run_path(str(path/"sdirk16-affine-linked-terminal-one-old-a-exclusion.py"))
u,_,Ball,pdet=provider["setup"](3584)
one,zero,peval,sep,margin,cover,tighten,hull,M,mu,add,mul,sub,scale,quo=(
  u[k]for k in ("one","zero","peval","sep","margin","cover","tighten","hull","M","mu","add","mul","sub","scale","quo"))
def encode(P):
 out=[[zero]*(P.degree(a)+1)for _ in range(P.degree(x)+1)]
 for (i,j),c in P.terms():out[i][j]=int(c.p)*one/int(c.q)
 return out
gh=[encode(G)for G in Gs];hh=encode(Hp)
slots_n=[(encode(Np),encode(Poly(Nf,x,a)),cap)for _,_,Np,Nf,cap in slots]
basis=[u[k]for k in ("R0","R1","R2")]
def ea(P,A):return [peval(v,A)for v in P]
def Dt(P):
 F=mu(P)
 return M([zero]+F),-M(F)
def Tq(P):
 (u,v),(r,s)=map(Dt,P)
 return [u,v+r,s]
def E_at(AL,role):
 BA=2*AL-one
 tau,d=(AL,BA)if role==0 else (BA,AL)
 Qt=hull([one,d]);Q=mul(Qt,[-tau,one])
 q0,q1,q2,q3=[M([zero]*j+Q)for j in range(4)]
 LT=([-q3,q2],[q2,-q1]);BT=([q2,-q1],[-q1,q0])
 Pa,fnc=(ea(P,AL)for P in slots_n[role][:2])
 Es=[]
 for Y in (zero,one,2*one):
  E=[mul(Qt,sub(scale(mul([-Y,one],add(L,scale(B,Y))),peval(Pa,Y)),
              scale(add(L,mul([tau+Y,-one],B)),3*peval(fnc,Y))))for L,B in zip(LT,BT)]
  Es.append(Tq(E))
 def interp3(v):
  f0,f1,f2=v;c=(f2-2*f1+f0)/2
  return [f0,f1-f0-c,c]
 return list(map(interp3,zip(*Es)))
def G_at(AL):
 mv=[ea(row,AL)for row in gh]
 return [add(*(scale(P,c)for P,c in zip(mv,R)))for R in basis]
def be(A,B):
 p,q,r=(sub(mul(A[i],B[j]),mul(A[j],B[i]))for i,j in ((1,0),(2,0),(2,1)))
 return sub(mul(p,r),mul(q,q))
def pval(AL,role):
 H=ea(hh,AL);P=be(G_at(AL),E_at(AL,role))
 assert len(H)==4 and len(P)==9
 A=[[zero]*i+F[::-1]+[zero]*(n-i-1)for F,n in ((H,8),(P,3))for i in range(n)]
 return pdet["numeric_det"](A)
def interpolation(degree,role):
 a0=-4095*one/512;da=one/8
 vals=[pval(a0+j*da,role)for j in range(degree+1)]
 res=[zero];q=[one]
 for j in range(degree+1):
  res=add(res,scale(q,vals[0]))
  if j<degree:
   vals=[(b-a)/(j+1)for a,b in zip(vals,vals[1:])]
   q=mul(q,[-(a0+j*da)/da,one/da])
 return res
def roots(P,bits):
 sep(P[-1]);return [tighten(P,x)or x for x in cover(P,bits)]
def compare_third(a,y,T,role):
 b=2*a-one;z=one;d=b if role==0 else a
 old=[one,a,b]
 Q=hull(old);K,C=u["ap"]["old_data"](a)
 gamma=sep(K[2]*(C[1]+one/3));L=peval(C,y)
 seed=[]
 for j,r in enumerate(old):
  Y=hull(old[:j]+old[j+1:])
  seed.append(scale(Y,one/sep(peval(K,r)*peval(Y,r))))
 def mod(R):
  F=add(*(scale(P,peval(R,r))for P,r in zip(seed,old)))
  U=quo(sub(mul(K,F),R),Q)
  return F,sub(scale(mul(C,U),one/gamma),F)
 R=u["RT"](T)
 find=sub(scale(mul([-z,one],K),L),scale(Q,(y-z)*gamma))
 Jf=[zero]+[v/(i+1)for i,v in enumerate(find)]
 FR,BR=mod(R);FF,BF=mod(Jf)
 r=peval(BR,y);p=peval(BF,y)
 cd=r*(L*(d-z)-peval(FF,d))+p*peval(FR,d)
 hw=mul(Q,hull([y,T]))
 D,N=M(hw),M([zero]+hw)
 q0,q1,q2,q3=[M([zero]*i+Q)for i in range(4)]
 O=[q2*q2-q1*q3,q0*q3-q1*q2,q1*q1-q0*q2]
 V0=add(scale(sub(find,Jf),r),scale(R,p))
 V1=sub(scale(add(FF,[L*z,-L]),r),scale(FR,p))
 VV=sub(scale(V0,L*peval(O,y)),scale(mul(O,V1),peval(mu(K),y)))
 cw=sum(v*N**i*D**(4-i)for i,v in enumerate(VV))
 return cd,cw


base_factors=((12,[-one,one]),(8,[-2*one,one]),(12,[-3*one,one]),(4,[-5*one,3*one]),
              (8,[one,-7*one,4*one]))
for role in (0,1):
 degree=94+6*slots_n[role][2]
 res=interpolation(degree,role)
 assert len(res)==degree+1
 sep(res[-1])
 factors=base_factors+(((4,[-17*one,39*one,-24*one,4*one]),)if role==1 else ())
 for power,P in factors:
  for _ in range(power):res=quo(res,P)
 assert len(res)==(85 if role==0 else 91)
 aa=roots(res,148)
 counts=[0,0,0];cuts=[]
 for AL in aa:
  H=ea(hh,AL);G=G_at(AL);E=E_at(AL,role)
  P=be(G,E)
  yy=roots(H,137);counts[0]+=len(yy)
  for Y in yy:
   if not peval(P,Y).contains0():continue
   counts[1]+=1
   p,q=ea(G,Y),ea(E,Y)
   if margin(p[-1])<margin(q[-1]):p,q=q,p
   for T in roots(p,127):
    if not peval(q,T).contains0():continue
    counts[2]+=1
    c,d=compare_third(AL,Y,T,role)
    cuts.append((margin(c),margin(d)))
 n,m,low=(26,72,9)if role==0 else (32,96,4)
 assert len(aa)==n and counts==[m,n,n] and len(cuts)==n
 assert min(v[0]for v in cuts)>Ball.unit//(1<<low)
 assert min(v[1]for v in cuts)>Ball.unit//(1<<30)
 print("Regular affine fresh terminal, old second 1, penultimate",("a","b")[role],
       ": degree",len(res)-1,"old/first/matched/terminal",len(aa),*counts,
       "strict thirds",2*len(cuts),flush=True)
