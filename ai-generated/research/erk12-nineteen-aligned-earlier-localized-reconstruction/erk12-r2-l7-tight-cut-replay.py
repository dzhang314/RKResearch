"""Exact residue gates for the L7 support and tight second proper cut.

Run with Python 3 and SymPy. This checks a finite-field nonvanishing
certificate for characteristic zero, not a finite-field RK theorem.
"""

if not __debug__:
    raise RuntimeError('Assertions are the exact residue checks.')

from itertools import permutations,combinations
from sympy import Poly,symbols
D5=(-1,20,-120,300,-330,132)
L6=(1,-42,420,-1680,3150,-2772,924)
X=symbols('Z')
def test_prime(p, sign=1):
 if pow(5,(p-1)//2,p)!=1:return
 def at(a,t):return sum(c*pow(t,i,p) for i,c in enumerate(a))%p
 roots=[x for x in range(p) if at(D5,x)==0]
 if len(roots)!=5:return
 sqrt5=sign*next(x for x in range(p) if x*x%p==5)%p
 a=(1-sqrt5*pow(5,-1,p))*pow(2,-1,p)%p;b=(1-a)%p
 kap=pow(a*a*(a-1)*(2*a-1)%p,-1,p)
 def mul(u,v):
  h=[0]*(len(u)+len(v)-1)
  for i,aa in enumerate(u):
   for j,bb in enumerate(v):h[i+j]=(h[i+j]+aa*bb)%p
  return h
 def J(u):return [0]+[c*pow(i,-1,p)%p for i,c in enumerate(u,1)]
 def det(M):
  n=len(M)
  return sum((-1)**sum(j[i]>j[k] for i in range(n) for k in range(i+1,n))* prod(M[i][j[i]] for i in range(n)) for j in permutations(range(n)))
 def prod(xs):
  a=1
  for x in xs:a*=x
  return a
 def P0(z):return Poly(z,X,modulus=p)
 def aspoly(ds):
  R=P0(0)
  for i,s in enumerate(ds):
   u=[s%p]
   for j in range(len(ds)):
    if i!=j:u=mul(u,[-j*pow((i-j)%p,-1,p),pow((i-j)%p,-1,p)])
   R+=P0(sum(c*X**k for k,c in enumerate(u)))
  return R
 def evalmod(seq,z,mod):
  q=P0(0)
  for v in reversed(seq):q=(q*z+v).rem(mod)
  return q
 outcomes={}
 for x,y in permutations(roots,2):
  X0=1-x
  Q2=[0,1]
  for z in roots:
   if z not in (x,y):Q2=mul(Q2,[-z,1])
  Q1=mul(Q2,[-y,1]);J1,J2=J(Q1),J(Q2)
  sr=[z for z in roots if z!=x]
  def M(u):
   tab=[]
   for z in sr:
    w=(u-z)%p
    v=w*at(J2,z)%p
    tab.append([v,z*v%p,z*at(L6,z)%p,w*at(J1,z)%p])
   return tab
  D=aspoly([det(M(u))%p for u in range(4)])
  if D.degree()!=3:
   outcomes[(x,y)]='degD';continue
  den=A=B=None
  for sel in combinations(range(4),3):
   def mini(u,swap):
    M0=M(u);tab=[[M0[i][j] for j in (0,1,2)] for i in sel]
    if swap>=0:
     for k,i in enumerate(sel):tab[k][swap]=M0[i][3]
    return det(tab)%p
   den=aspoly([mini(u,-1) for u in range(3)])
   A=aspoly([mini(u,1) for u in range(3)])
   B=aspoly([mini(u,0) for u in range(3)])
   if D.gcd(A).degree()==0 and D.gcd(den).degree()==0:break
  else:
   outcomes[(x,y)]='cramer';continue
  T=((A+B)*A.invert(D)*pow(X0%p,-1,p)).rem(D)
  U=(P0(1-X)*pow(X0%p,-1,p)).rem(D)
  checks=[T,T-1,2*T-1,T-a,T-b]
  if any(D.gcd(v).degree()>0 for v in checks):
   outcomes[(x,y)]='poles';continue
  def pstar(t): return (kap*t*t*(t-1)*(2*t-1)).rem(D)
  def F(t):
   z=(t*X0).rem(D)
   return (z*evalmod(D5,z,D)).rem(D)
  A0=P0(a);B0=P0(b);C0=P0(1)
  gs=[((q-U)*F(q)*pstar(q).invert(D)).rem(D) for q in (A0,B0,T)]
  allnodes=[A0,B0,C0,T]
  G=P0(0)
  for atidx,g in zip([0,1,3],gs):
   q=allnodes[atidx]; term=g
   for j,v in enumerate(allnodes):
    if j!=atidx:term=(term*(U-v)*((q-v).rem(D)).invert(D)).rem(D)
   G=(G+term).rem(D)
  H=[P0(0),P0(1)]
  for q in (A0,B0,C0,T):
   nxt=[P0(0) for _ in range(len(H)+1)]
   for j,v in enumerate(H):
    nxt[j]=(nxt[j]-q*v).rem(D);nxt[j+1]=(nxt[j+1]+v).rem(D)
   H=nxt
  intcoef=[(P0(q)-2*kap*h)*pow(i+1,-1,p) for i,(q,h) in enumerate(zip([0,0,-kap,4*kap,-5*kap,2*kap],H))]
  I=evalmod([P0(0)]+intcoef,U,D)
  gate=(G*I*(2*T-1)-2*(U-a)*(U-b)*(T-U)*(U-1)*F(U)).rem(D)
  gg=D.gcd(gate)
  outcomes[(x,y)]=('ok' if gg.degree()==0 else 'gcd'+str(gg.degree()))
 print(p,roots,{q:list(outcomes.values()).count(q) for q in sorted(set(outcomes.values()))},{k:v for k,v in outcomes.items() if v!='ok'},flush=True)
 return all(v=='ok' for v in outcomes.values())
assert test_prime(491)
assert test_prime(491,-1)


def row_nine_and_overlaps():
 for p in (113,131):
  def at(f,x):
   return sum(v*pow(x,i,p) for i,v in enumerate(f))%p
  def mul(f,g):
   out=[0]*(len(f)+len(g)-1)
   for i,a in enumerate(f):
    for j,b in enumerate(g):
     out[i+j]=(out[i+j]+a*b)%p
   return out
  def J(f):
   return [0]+[v*pow(i,-1,p)%p for i,v in enumerate(f,1)]
  def det(M):
   n=len(M); ans=0
   for perm in permutations(range(n)):
    term=(-1)**sum(perm[i]>perm[j] for i in range(n) for j in range(i+1,n))
    for i,j in enumerate(perm):term*=M[i][j]
    ans+=term
   return ans%p
  roots=[t for t in range(p) if at(D5,t)==0]
  assert roots==([7,21,57,93,107] if p==113 else [21,41,66,91,111])
  if p==113:
   d1=d2=1
   for a in roots:
    Q=[0,1]
    for z in roots:
     if z!=a:Q=mul(Q,[-z,1])
    P1=J(Q)
    def K(t):return at(P1,t)*pow(t*at(L6,t)%p,-1,p)%p
    for s,t in combinations([z for z in roots if z!=a],2):
     b=(1+a)*pow(2,-1,p)
     d1=d1*(K(s)-K(t))%p
     d2=d2*((b-s)*K(s)-(b-t)*K(t))%p
   assert (d1,d2)==(103,21)
   print("prime 113: overlap differences 103, fixed-row-nine overlap differences 21")
  else:
   prod=1
   for a,y in permutations(roots,2):
    Q2=[0,1]
    for z in roots:
     if z not in (a,y):Q2=mul(Q2,[-z,1])
    J1,J2=J(mul(Q2,[-y,1])),J(Q2)
    M=[]
    for z in roots:
     if z==a:continue
     w=((1+a)*pow(2,-1,p)-z)%p
     u=w*at(J2,z)
     M.append([u,z*u,z*at(L6,z),w*at(J1,z)])
    prod=prod*det(M)%p
   assert prod==104
   print("prime 131: row-nine first omission, all 20 determinant product 104")
row_nine_and_overlaps()
