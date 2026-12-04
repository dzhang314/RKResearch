#!/usr/bin/env python3
"""Exact bivariates and guarded degree-23 fibre for an anchored quintic."""
import sympy as s
from itertools import combinations
from flint import fmpq,fmpq_mpoly_ctx
a,b,u,v,p,q,X,T=s.symbols('a b u v p q X T')
Q=T**4+u*T**3+v*T**2+p*T+q
Q=s.expand(Q.subs(s.solve([s.integrate(T**i*Q,(T,0,1)) for i in (1,2)],(p,q))))
QX=s.expand(a**4*Q.subs(T,X/a))
R=fmpq_mpoly_ctx.get(('a','b'))
A,B=R.gens(); Z=R.constant(0); O=R.constant(1)
def cv(x):return R.from_dict({I:fmpq(str(c)) for I,c in s.Poly(x,a,b,domain=s.QQ).terms()})
def strip(x,*ss):
  assert x
  for y in ss:
    assert y
    while x%y==0:x//=y
  return x
L=[]; M=[]
for i in (0,1):
    r=s.Poly(QX,X)
    F=s.Poly(s.cancel(sum(c*((1-b**(j+i+2))/(j+i+2)-(1-b**(j+i+3))/(j+i+3)) for (j,),c in r.terms())/(b-1)**2),u,v)
    L.append([cv(F.coeff_monomial(w)) for w in (u,v)])
    M.append(cv(F.coeff_monomial(1)))
D=L[0][0]*L[1][1]-L[0][1]*L[1][0]
U=-M[0]*L[1][1]+M[1]*L[0][1]
V=-L[0][0]*M[1]+L[1][0]*M[0]
D0=strip(D,A,B-1)
D1=strip(U,A,B-1)
D2=strip(V,A,B-1)
R1=D0.resultant(D1,'b');R2=D0.resultant(D2,'b')
assert D0.degrees()==(4,6) and R1.degrees()==(33,0) and R2.degrees()==(39,0)
E=R1.gcd(R2)
W23=max(E.factor()[1],key=lambda x:x[0].degrees()[0])[0]
assert W23.degrees()==(23,0)
Dg=(A-1)**4*W23
assert E%Dg==0 and (E//Dg).degrees()==(0,0)
print("consistent zero pivot: degree 33/39 projections, exact degree-23 residual",flush=True)
P=[Z]*5
for j in range(5):
    F=QX.coeff(X,j)
    P[j]=D*cv(F.subs({u:0,v:0}))+U*cv(F.coeff(u))+V*cv(F.coeff(v))
assert P[4]==D
K=[Z]*7
for j,y in enumerate(P):
    for i,z in enumerate((A*B,-A-B,O)):K[i+j]+=y*z
G=[[sum(c/((i+j+k+2)*(i+j+k+3)) for k,c in enumerate(K)) for j in range(3)] for i in range(6)]
def det(X,Y,W):
  return X[0]*(Y[1]*W[2]-Y[2]*W[1])-X[1]*(Y[0]*W[2]-Y[2]*W[0])+X[2]*(Y[0]*W[1]-Y[1]*W[0])
Mins=[strip(det(*(G[i] for i in I)),A,B-1,D0) for I in combinations(range(6),3)]
assert len(Mins)==20 and all(q.degrees()==(21,27) for q in Mins)

from flint import fmpz_mod_mpoly_ctx,fmpz
p=10000000141
assert fmpz(p).is_prime()
MC=fmpz_mod_mpoly_ctx.get(('a','b'),p)
def mod(c):
    assert int(c.q)%p
    return int(c.p)*pow(int(c.q),-1,p)%p
def cvm(P):
    return MC.from_dict({I:mod(c) for I,c in P.terms()})
MP=[cvm(z) for z in Mins]
assert all(z.degrees()[1]==27 for z in MP)
res0=Mins[0].resultant(Mins[1],"b")
assert res0.degrees()==(927,0) and cvm(res0).degrees()==(927,0)
guard=(A-1)**36*W23**9
assert res0%guard==0 and cvm(guard).degrees()==(243,0)
clean=cvm(res0//guard)
assert clean.degrees()==(684,0)
for j in (2,3,4):
    rr=MP[0].resultant(MP[j],"b")
    assert rr.degrees()==(927,0)
    clean=clean.gcd(rr)
assert clean.degrees()==(0,0)
print("nonzero pivot: exact projection degree927, stripped degree684 and residue gcd1",flush=True)
from flint import fmpq_poly,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
FFcoeff=[fmpq(0)]*24
for (i,j),z in W23.terms():
    assert j==0
    FFcoeff[i]=z
FIELDS=[FFcoeff]
P0=fmpq_poly([]);P1=fmpq_poly([1]);AP=fmpq_poly([0,1])
def trim(T):
  while T and not T[-1]:T.pop()
  return T
def coeff_b(Z):
  if not Z:return []
  T=[P0]*(Z.degrees()[1]+1)
  for (i,j),c in Z.terms():T[j]=(T[j]+c*APs[i])%F
  return trim(T)
def divinv(q):
  g,l,m=q.xgcd(F)
  assert g==1
  return l%F
def rem(P,Q):
  if not Q:raise ValueError('zero divisor')
  P=P[:]; qi=divinv(Q[-1])
  while len(P)>=len(Q):
    c=(P[-1]*qi)%F
    j0=len(P)-len(Q)
    for i,v in enumerate(Q):P[i+j0]=(P[i+j0]-c*v)%F
    trim(P)
  return P
def gcdp(P,Q):
  while Q:P,Q=Q,rem(P,Q)
  if P:
    a=divinv(P[-1])
    P=[(a*x)%F for x in P]
  return P
def evalp(P,y):
  q=P0
  for x in reversed(P):q=(q*y+x)%F
  return q
for f in FIELDS:
  F=fmpq_poly(f)/f[-1]
  facs=F.factor()[1]
  assert len(facs)==1 and facs[0][0].degree()==23 and facs[0][1]==1
  APs=[P1]
  for i in range(43):APs.append((APs[-1]*AP)%F)
  sDs=[coeff_b(q) for q in (D0,D1,D2)]
  gg=gcdp(gcdp(sDs[0],sDs[1]),sDs[2])
  assert len(gg)==2
  b0=-gg[0]
  assert all(evalp(q,b0)==0 for q in sDs)
  QQ=[coeff_b(q) for q in Mins]
  cubic=[(-b0**3)%F,(3*b0**2)%F,(-3*b0)%F,P1]
  assert all(not rem(q,cubic) for q in QQ)
  p=10000000141
  FP=fmpz_mod_poly_ctx(p)
  fF=FP([mod(x) for x in F.coeffs()])
  assert fF.degree()==23 and fF.gcd(fF.derivative())==1
  for ff,e in fF.factor()[1][:1]:
    C=fq_default_ctx(modulus=ff);PP=fq_default_poly_ctx(C);aa=C.gen()
    vv=lambda h:sum((mod(x)*aa**i for i,x in enumerate(h.coeffs())),C.zero())
    QM=[PP([vv(x) for x in q]) for q in QQ]
    g=QM[0]
    for q in QM[1:]:g=g.gcd(q)
    assert QM[0].degree()==27 and g==PP([-vv(b0),C.one()])**3
  aa=lambda P:evalp(coeff_b(P),b0)
  ll=[[aa(z) for z in row] for row in L]; mm=[aa(z) for z in M]
  assert aa(D)==0 and aa(U)==0 and aa(V)==0
  assert any(x for row in ll for x in row)
  i,j=next((i,j) for j in range(2) for i in range(2) if ll[i][j])
  row=ll[i]; t=1-j
  aa_u=[P0,P0]
  bb_u=[P0,P0]
  aa_u[j]=(-mm[i]*divinv(row[j]))%F
  aa_u[t]=P0
  bb_u[j]=(-row[t]*divinv(row[j]))%F
  bb_u[t]=P1
  for rr,k in zip(ll,mm):
    assert (k+sum(x*y for x,y in zip(rr,aa_u)))%F==0
    assert sum(x*y for x,y in zip(rr,bb_u))%F==0
  P=[[],[]]
  for k in range(5):
    z=QX.coeff(X,k)
    base=aa(cv(z.subs({u:0,v:0})))
    U1,V1=(aa(cv(z.coeff(t))) for t in (u,v))
    P[0].append((base+U1*aa_u[0]+V1*aa_u[1])%F)
    P[1].append((U1*bb_u[0]+V1*bb_u[1])%F)
  assert (P[0][4],P[1][4])==(P1,P0)
  def smul(P,Q):
    S=[P0]*(len(P)+len(Q)-1)
    for i,x in enumerate(P):
      for j,y in enumerate(Q):S[i+j]=(S[i+j]+x*y)%F
    return trim(S)
  def adds(P,Q):
    S=[P0]*max(len(P),len(Q))
    for i,x in enumerate(P):S[i]=x
    for i,x in enumerate(Q):S[i]=(S[i]+x)%F
    return trim(S)
  def negs(P):return [-x for x in P]
  def small_det(rows):
    X,Y,W=rows
    out=[]
    for i,j,k in ((0,1,2),(1,2,0),(2,0,1)):
      out=adds(out,smul(X[i],adds(smul(Y[j],W[k]),negs(smul(Y[k],W[j])))))
    return out
  pp=[smul(q,[(AP*b0)%F,(-AP-b0)%F,P1]) for q in P]
  GG=[[trim([sum(q/fmpq((i+j+k+2)*(i+j+k+3)) for k,q in enumerate(ll))%F for ll in pp]) for j in range(3)] for i in range(6)]
  g=[]
  for I in combinations(range(6),3):
    z=small_det([GG[i] for i in I])
    g=gcdp(g,z)
  assert g==[P1]
  print('degree-23 field: only zero-pivot b; actual affine parameter gcd1',flush=True)

print('anchored quintic with two true left and two true right ports excluded')
