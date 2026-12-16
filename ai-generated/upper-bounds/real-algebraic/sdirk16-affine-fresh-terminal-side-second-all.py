#!/usr/bin/env python3
"""Shared exact regular affine fresh-terminal replay for all old second labels."""
assert __debug__
from sympy import Symbol, Poly, Rational, QQ, interpolate, expand, cancel, integrate, invert

a,x=Symbol("a"),Symbol("X")
b=2*a-1
D=a**3-7*a*a+10*a-2
S=a*a-4*a+2
e=4*a**3-24*a*a+39*a-17
h=3*a-5
H0=(a-3)*(a-2)**2*(a-1)**3
P3=2*a**3-14*a*a+23*a-9
P5=a**5-14*a**4+60*a**3-90*a*a+45*a-6
U1=4*a*a-7*a+1
K=-1+2*x-x*x/2-h*(x-1)*(x-a)/D
J=lambda f:integrate(f,x)
kp=Poly(K,x)
d0=2*kp.nth(2)/3-1
C=1+kp.nth(1)+d0+d0*(x-1)/(2*K.subs(x,a))+2*kp.nth(2)*x/3
gamma=H0/(3*S*D**2)
Kn=cancel(2*D*K)
Cn=cancel(3*S*D*C)
fn=expand(J(Kn)-Kn)
Q=(x-1)*(x-a)*(x-b)
old=(Rational(1),a,b)
RX=Poly(J(x*K),x)
PX=h*(x*x-2*(a+1)*x)+4*a**3-18*a*a+26*a-12
assert cancel(Kn.subs(x,1)-D)==cancel(Kn.subs(x,a)+D*S)==cancel(Kn.subs(x,b)+e*S)==0
assert expand(Cn*Kn-2*H0*Q+3*S*D*fn)==0

BB=[]
for i in range(5):
 R=x**i
 F=interpolate([(z,cancel(R.subs(x,z)/K.subs(x,z)))for z in old],x)
 U=cancel((K*F-R)/Q)
 BB.append(Poly(cancel(2*H0*e/D*(C*U/gamma-F)),x))
assert cancel(4*e*x+2*D/H0*sum(RX.nth(i)*B.as_expr()for i,B in enumerate(BB))-PX)==0

# Tuple entries: old index, cleared C(z), row scale d_z, correction scale D*R_X,
# normalized terminal old read scale, and old-degree profiles of H and G.
zspec={
 2:(-P3,3*S,-24*D,-12*H0,(7,5,5,4),(10,8,8)),
 1:(-(a-2)*P5,3*S*D,-24*D*e,-12*H0*e,(10,9,8,7),(13,12,11)),
 0:((a-3)*U1,3*D,24*D*e,12*H0*e,(6,6,5,4),(9,9,8)),
}
shapes={}
for i,(Cs,ds,hs,gs,hcap,gcap) in zspec.items():
 z=old[i]
 AZ=ds+(z-x-2)*Cs
 h0=cancel(hs*RX.as_expr().subs(x,z)-4*e*ds*z+4*e*Cs*x)
 H=Poly(expand(AZ*PX+h0),x,a)
 G=[Poly(cancel((AZ*(h*B.as_expr()-B.nth(2)*PX)+h*gs*z**j-B.nth(2)*h0)/e),x,a)
    for j,B in enumerate(BB)]
 assert H.degree(x)==3 and tuple(max(k for ((j,k),c)in H.terms()if j==l)for l in range(4))==hcap
 assert all(F.degree(x)<=2 for F in G)
 assert tuple(max(k for F in G for ((j,k),c)in F.terms()if j==l)for l in range(3))==gcap
 assert expand(Poly(H.as_expr(),x).nth(3)+h*Cs)==0
 assert not cancel(Cs.subs(a,Rational(5,3)))==0
 shapes[i]=(H,G,AZ)

# Tuple entries: old penultimate, scalar eta and sigma, and the endpoint old cap.
bspec={0:(S,-1,9),1:(1,1,7),2:(D,e,10)}
slots={j:(Poly(cancel((sig*Cn-3*eta*fn)/(x-old[j])),x,a),eta*fn,cap)
       for j,(eta,sig,cap)in bspec.items()}

Y,T=Symbol("Y"),Symbol("T")
m=tuple(Symbol("m"+str(i))for i in range(8))
def fm(P,j=0):
 return sum(c*m[i+j]for (i,),c in Poly(P,x).terms())
q0,q1,q2,q3=[fm(Q,j)for j in range(4)]
L0=x*(q2-T*q1)-(q3-T*q2)
B0=q2-T*q1+x*(T*q0-q1)
Ecoeff={}
for j,(N,F,cap)in slots.items():
 tau=old[j]
 Qp=cancel(Q/(x-tau))
 Einner=Qp*((x-Y)*N.as_expr().subs(x,Y)*(L0+Y*B0)-3*F.subs(x,Y)*(L0+(tau+Y-x)*B0))
 E=expand(fm((x-T)*(J(Einner)-Einner)))
 EP=Poly(E,Y,a)
 assert EP.degree(Y)==2 and EP.degree(a)==cap
 Ecoeff[j]=[Poly(c,Y,a,domain=QQ).as_expr()for c in Poly(E,T,*m).coeffs()]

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



# These finite and reciprocal simple centers certify the old factors
# before specialization of the sealed scalar moments.
guards_by_z={
 2:((a-1,3,False,3,3),(a-2,2,False,2,2),(a-3,1,False,1,1),
    (P3,b,False,1,1),(P3,0,True,2,0)),
 1:((a-1,3,False,3,3),(a-2,2,False,3,3),(a-2,0,True,2,0),
    (a-3,1,False,1,1),(P5,a,False,1,1),(P5,0,True,2,0)),
 0:((a-1,3,False,3,3),(a-2,2,False,2,2),(a-3,1,False,2,2),
    (a-3,0,True,2,0),(U1,1,False,1,1),(U1,0,True,2,0)),
}
eligible={2:(0,1),1:(0,2),0:(1,2)}
def verify_local(roles):
 assert all(Poly(p,a,domain=QQ).is_irreducible for p in (P3,P5,U1,e))
 for i in roles:
  H,G,AZ=shapes[i]
  HH=H.as_expr().subs(x,Y)
  GG=[v.as_expr().subs(x,Y)for v in G]
  if i==0:
   # Only z=1 uses the bounded branch at old infinity.
   assert Poly(HH,a).nth(6)==48*(Y-1)
   assert -Poly(HH,a).nth(5).subs(Y,1)/48==Rational(-1,2)
   for g in GG:
    GP=Poly(g,a)
    assert GP.nth(9).subs(Y,1)==0
    assert expand(GP.nth(8).subs(Y,1)-GP.nth(9).diff(Y).subs(Y,1)/2)==0
  for p,y0,rev,vg,ve in guards_by_z[i]:
   prime=Poly(p,a,domain=QQ);A=coeffs(HH,3,rev)
   assert any(not c.rem(prime).is_zero for c in A)
   y=hensel(A,y0,prime,4);M=prime**4
   assert min(order(evma(coeffs(g,2,rev),y,M),prime,4)for g in GG)==vg
   for j in eligible[i]:
    assert min(order(evma(coeffs(f,2,rev),y,M),prime,4)for f in Ecoeff[j])==ve

 # For (z,tau)=(1,b),(a,b), two simple PX centres each pay e^2.
 ep=Poly(e,a,domain=QQ)
 co=[c.rem(ep)for c in coeffs(PX.subs(x,Y),2)]
 n0=[c.rem(ep)for c in coeffs(slots[2][0].as_expr().subs(x,Y),2)]
 k=(n0[-1]*invert(co[-1],ep)).rem(ep)
 assert all((n-k*c).rem(ep).is_zero for n,c in zip(n0,co))
 assert (co[1]**2-4*co[2]*co[0]).gcd(ep).degree()==0
 for i in roles:
  if i==2:continue
  H,_,AZ=shapes[i]
  az=[c.rem(ep)for c in coeffs(AZ.subs(x,Y),1)]
  yb=(-az[0]*invert(az[1],ep)).rem(ep)
  assert evma(co,yb,ep).gcd(ep).degree()==0
  assert all((v-w).rem(ep).is_zero for v,w in
             zip(coeffs(H.as_expr().subs(x,Y),3),coeffs(AZ.subs(x,Y)*PX.subs(x,Y),3)))
 assert e.subs(a,Rational(5,3))


from pathlib import Path
from runpy import run_path
from sys import argv

def run(roles):
 verify_local(roles)
 if roles==(0,):
  print("Shared six exact Hensel guards, e-root pair, and both infinity degree caps checked.",flush=True)
 else:
  print("Exact side-second local Hensel guards, e-root pair, and weighted degree caps checked.",flush=True)
 path=Path(__file__).resolve().parent
 provider=run_path(str(path/"sdirk16-affine-linked-terminal-one-old-a-exclusion.py"))
 u,_,Ball,pdet=provider["setup"](3584 if roles==(0,) else 4096)
 one,zero,peval,sep,margin,cover,tighten,hull,M,mu,add,mul,sub,scale,quo=(
   u[k]for k in ("one","zero","peval","sep","margin","cover","tighten","hull","M","mu","add","mul","sub","scale","quo"))
 def encode(P):
  out=[[zero]*(P.degree(a)+1)for _ in range(P.degree(x)+1)]
  for (i,j),c in P.terms():out[i][j]=int(c.p)*one/int(c.q)
  return out
 gnum={i:([encode(v)for v in G],encode(H))for i,(H,G,_) in shapes.items()}
 slots_n={i:(encode(N),encode(Poly(F,x,a)),cap)for i,(N,F,cap)in slots.items()}
 basis=[u[k]for k in ("R0","R1","R2")]
 def ea(P,A):return [peval(v,A)for v in P]
 def Dt(P):
  F=mu(P)
  return M([zero]+F),-M(F)
 def Tq(P):
  (u,v),(r,s)=map(Dt,P)
  return [u,v+r,s]
 def E_at(AL,j):
  old=[one,AL,2*AL-one]
  tau=old[j]
  Qt=hull(old[:j]+old[j+1:]);Q=mul(Qt,[-tau,one])
  q0,q1,q2,q3=[M([zero]*j+Q)for j in range(4)]
  LT=([-q3,q2],[q2,-q1]);BT=([q2,-q1],[-q1,q0])
  Pa,fnc=(ea(P,AL)for P in slots_n[j][:2])
  Es=[]
  for Y in (zero,one,2*one):
   E=[mul(Qt,sub(scale(mul([-Y,one],add(L,scale(B,Y))),peval(Pa,Y)),
               scale(add(L,mul([tau+Y,-one],B)),3*peval(fnc,Y))))for L,B in zip(LT,BT)]
   Es.append(Tq(E))
  def interp3(v):
   f0,f1,f2=v;c=(f2-2*f1+f0)/2
   return [f0,f1-f0-c,c]
  return list(map(interp3,zip(*Es)))
 def G_at(AL,i):
  mv=[ea(row,AL)for row in gnum[i][0]]
  return [add(*(scale(P,c)for P,c in zip(mv,R)))for R in basis]
 def be(A,B):
  p,q,r=(sub(mul(A[i],B[j]),mul(A[j],B[i]))for i,j in ((1,0),(2,0),(2,1)))
  return sub(mul(p,r),mul(q,q))
 def pval(AL,i,j):
  H=ea(gnum[i][1],AL);P=be(G_at(AL,i),E_at(AL,j))
  assert len(H)==4 and len(P)==9
  A=[[zero]*i+F[::-1]+[zero]*(n-i-1)for F,n in ((H,8),(P,3))for i in range(n)]
  return pdet["numeric_det"](A)
 def interpolation(degree,i,j):
  a0=-4095*one/512;da=one/8
  vals=[pval(a0+l*da,i,j)for l in range(degree+1)]
  res=[zero];q=[one]
  for j in range(degree+1):
   res=add(res,scale(q,vals[0]))
   if j<degree:
    vals=[(b-a)/(j+1)for a,b in zip(vals,vals[1:])]
    q=mul(q,[-(a0+j*da)/da,one/da])
  return res
 def roots(P,bits):
  sep(P[-1]);return [tighten(P,x)or x for x in cover(P,bits)]
 def compare_third(a,y,T,i,j):
  b=2*a-one
  old=[one,a,b];z=old[i];d=old[3-i-j]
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



 role_results={
  (0,1):(136,84,26,72,9,30),
  (0,2):(154,90,32,96,4,30),
  (2,0):(158,106,40,118,9,30),
  (2,1):(146,94,28,84,6,30),
  (1,0):(200,124,50,144,12,44),
  (1,2):(206,118,38,110,3,39),
 }
 for (i,j),(degree,retained,n,m,old_min,fresh_min)in role_results.items():
  if i not in roles:continue
  cap=slots_n[j][2]
  assert degree==(94,146,104)[i]+6*cap
  res=interpolation(degree,i,j)
  assert len(res)==degree+1
  sep(res[-1])
  # Each dropped factor is a forbidden regular parameter of the literal role.
  tail=([one,-7*one,4*one],[-6*one,45*one,-90*one,60*one,-14*one,one],
        [-9*one,23*one,-14*one,2*one])[i]
  factors=((12,[-one,one]),(16 if i==1 else 8,[-2*one,one]),
           (12 if i==0 else 4,[-3*one,one]),(4,[-5*one,3*one]),(8,tail))
  if i!=2 and j==2:factors+=((4,[-17*one,39*one,-24*one,4*one]),)
  for power,P in factors:
   for _ in range(power):res=quo(res,P)
  assert len(res)==retained+1
  aa=roots(res,148)
  counts=[0,0,0];cuts=[]
  for AL in aa:
   H=ea(gnum[i][1],AL);G=G_at(AL,i);E=E_at(AL,j)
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
     c,d=compare_third(AL,Y,T,i,j)
     cuts.append((margin(c),margin(d)))
  assert len(aa)==n and counts==[m,n,n] and len(cuts)==n
  assert min(v[0]for v in cuts)>Ball.unit//(1<<old_min)
  assert min(v[1]for v in cuts)>Ball.unit//(1<<fresh_min)
  names=("1","a","b")
  print("Regular affine fresh terminal, old second",names[i]+("," if i==0 else ""),"penultimate",names[j],
        ": degree",retained,"old/first/matched/terminal",len(aa),*counts,
        "strict thirds",2*len(cuts),flush=True)


if __name__=="__main__":
 if argv[1:]==["--clock-one"]:
  run((0,))
 elif argv[1:]==["--all-old-second"]:
  run((0,))
  run((2,1))
 else:
  run((2,1))
