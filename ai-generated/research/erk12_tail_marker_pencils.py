"""Exact fourth-read marker pencils, with padded projective reductions.

The weighted providers supply only the true scalar probe and next cutoff
coefficient frames. No weighted reconstruction is repeated in this module.
"""
from collections import Counter
from itertools import combinations, permutations
from sympy import Poly, symbols
from sympy.polys.agca.extensions import FiniteExtension

p = 1277
X = symbols("X")
Fcoef = [0,-1,20,-120,300,-330,132]
Scoef = Fcoef[1:]
RR = (340,561,639,717,938)

class Place:
    def __init__(self, g):
        self.field = FiniteExtension(g)
        self.zero, self.one = self.field.zero, self.field.one
        self.x = self.field.generator

    def c(self, v):
        return self.field(int(v) % p)

def trim(x):
 while x and not x[-1]:x.pop()
 return x
def at(F,y):
 v=y.ext.zero
 for x in reversed(F):v=v*y+x
 return v
def pdiv(F,a):
 q=F[1:]
 for i in range(len(q)-1,0,-1):q[i-1]+=a*q[i]
 if q:assert not F[0]+a*q[0], (F,a)
 return q
def vsub(F,G):
 return [x-y for x,y in zip(F,G)]
def dot(F,G):return sum(x*y for x,y in zip(F,G))
def rem(F,G):
 F=F[:]
 ig=G[-1].inverse()
 while len(F)>=len(G):
  j=len(F)-len(G);v=F[-1]*ig
  for i,g in enumerate(G):F[i+j]-=v*g
  trim(F)
 return F
def gcd(F,G):
 F=trim(F[:]);G=trim(G[:])
 while G:F,G=G,rem(F,G)
 if F:
  c=F[-1].inverse();F=[v*c for v in F]
 return F
def res(F,G,m,n,ff):
 F=trim(F[:]);G=trim(G[:])
 if not F or not G:return ff.zero
 u,v=len(F)-1,len(G)-1
 if u<m and v<n:return ff.zero
 c=(-1)**((m-u)*n)*G[-1]**(m-u)*F[-1]**(n-v)
 while len(G)>1:
  m,n=len(F)-1,len(G)-1
  if m<n:F,G=G,F;c*=(-1)**(m*n);continue
  r=rem(F,G)
  if not r:return ff.zero
  c*=(-1)**(m*n)*G[-1]**(m-len(r)+1)
  F,G=G,r
 return c*G[0]**(len(F)-1)
def rref_null(columns,height,ff):
 assert all(len(c)==height for c in columns)
 A=[v[:] for v in columns]
 j=0;piv=[]
 for i in range(height):
  w=next((k for k in range(j,len(A)) if A[k][i]),None)
  if w is None:continue
  A[j],A[w]=A[w],A[j]
  v=A[j][i].inverse();A[j]=[x*v for x in A[j]]
  for k in range(len(A)):
   if k==j:continue
   a=A[k][i]
   if a:A[k]=[x-a*y for x,y in zip(A[k],A[j])]
  piv.append(i);j+=1
  if j==len(A):break
 assert j==len(A),(piv,A)
 Q=[]
 for i in range(height):
  if i in piv:continue
  v=[ff.zero]*height;v[i]=ff.one
  for j,k in enumerate(piv):v[k]=-A[j][i]
  assert all(not dot(v,c) for c in columns)
  Q.append(v)
 return Q
def deform(ell,P,Q,xi,n,ff):
 # fixed B, S=Q; all passed with exact padding through degree n
 pcoef=[ff.zero]*(len(P)+1)
 for j,v in enumerate(P):
  pcoef[j]+=ell*v
  pcoef[j+1]+=v
 assert len(pcoef)==n+2
 si,pi=at(Q,xi),at(pcoef,xi)
 assert si and pi
 B=pdiv([si*c-pi*d for c,d in zip(pcoef,Q+[ff.zero])],xi)
 assert len(B)==n+1
 return B,pcoef
def bezrows(B,S,ff):
 # vector of x coefficients for each r coefficient: all indices increasing
 n=len(B)-1
 G=[[ff.zero]*n for _ in range(n)]
 for i in range(1,n+1):
  for j in range(i):
   c=B[i]*S[j]-S[i]*B[j]
   for k in range(i-j):G[j+k][i-1-k]+=c
 return G
def interpol_pol(v,ff):
 # Newton forward differences; evaluate at consecutively 0,...
 f=[ff.zero]*len(v);B=[ff.one]
 for k in range(len(v)):
  a=v[0]
  for j,w in enumerate(B):f[j]+=a*w
  v=[b-a for a,b in zip(v,v[1:])]
  nB=[ff.zero]*(len(B)+1)
  for j,w in enumerate(B):
   w=w/(k+1);nB[j]-=k*w;nB[j+1]+=w
  B=nB
 return trim(f)

def quintic_marker(b,P,ff):
 xi=ff.one-ff.x
 ell=ff.c(b-1)
 S=[ff.c(x) for x in Scoef]
 P=[ff.c(x) for x in P]
 B,Pe=deform(ell,P,S,xi,5,ff)
 assert all(at(B,ff.c(1-u)) for u in RR)
 span=[S+[ff.zero],[ff.zero]+S,B+[ff.zero],[ff.zero]+B]
 proj=rref_null(span,7,ff)
 G=bezrows(B,S,ff)
 kg=[[dot(pr,row+[ff.zero]*2) for pr in proj] for row in G]
 assert not any(x for row in kg[3:] for x in row)
 assert any(kg[2])
 kg=kg[:3]
 prim=[[(pr[i+3]+ell*pr[i+2])/(i+2) for pr in proj] for i in range(4)]
 def cases(r):
  return ([at([row[k] for row in G],r) for k in range(5)],
          [at([row[j] for row in kg],r) for j in range(3)])
 def ck(K,k):
  return dchecks(K,prim,k)
 f,_=checks_aff(lambda r:ck(*cases(r)),36,ff)
 return dinfs(G[-1],prim,kg[-1]),f,cases,ck

def checks_aff(fram,deg,ff):
 # fram returns (D coefficients, quotient obstruction polynomials) in both d charts.
 # Caller separately handles r infinity.
 vals=[]
 for r in range(deg+1):
  v=[]
  for Kp,P in fram(ff.c(r)):
   v.extend(res(Kp,qq,4,3,ff) for qq in P)
  vals.append(v)
 norms=[interpol_pol(list(y),ff) for y in zip(*vals)]
 f=[]
 for nn in norms:f=gcd(f,nn)
 return f,norms
def dchecks(K,prim,k=None):
 ff=K[0].ext
 out=[]
 for Kp,dprim in ((K,prim),(K[::-1],prim[::-1])):
  gcols=[[ff.zero]*len(dprim[0]) for _ in range(4)]
  for i,col in enumerate(dprim):
   for j in range(4-i):
    x=Kp[i+j+1]
    for s in range(len(col)):gcols[j][s]+=x*col[s]
  P=[[k[i]*v[j]-k[j]*v[i] for v in gcols] for i,j in ((1,2),(2,0),(0,1))] if k is not None else list(map(list,zip(*gcols)))
  out.append((Kp,P))
 return out
def dinfs(K,prim,k=None):
 out=[]
 for D,P in dchecks(K,prim,k):
  Q=D[:]
  for q in P:Q=gcd(Q,q)
  out.append(len(Q)-1)
 return out
def quartic_marker(a,b,P,ff,which):
 xi=ff.one-ff.x
 ell=ff.c(b-1)
 h=ff.c(1-a)
 S=pdiv([ff.c(x) for x in Fcoef[1:]],h)
 P=[ff.c(x) for x in P]
 assert not P[0] and len(P)==6
 if which:
  B,Pe=deform(ell,P[1:],S,xi,4,ff)
 else:
  Pe=P
  si,pi=at(S,xi),at(Pe,xi)
  assert si and pi
  B=pdiv([si*c-pi*d for c,d in zip(Pe,S+[ff.zero])],xi)
 assert all(at(B,ff.c(1-u)) for u in RR if u!=a)
 si,pi=at(S,xi),at(Pe,xi)
 Z=[(h-xi)*c+pi*d for c,d in zip(B,S)]
 assert at(Z,h)==si*at(Pe,h) and at(Z,h)
 basis=lambda F: [F+[ff.zero],[ff.zero]+F]
 def prim_v(proj,i):
  if which:return [(v[i+2]+ell*v[i+1])/(i+2) for v in proj]
  return [v[i+2]/(i+2) for v in proj]
 prims=lambda proj:[prim_v(proj,i) for i in range(4)]
 # If none of the first four clocks is the proper host, their whole
 # hull is B + t S. No unknown omitted root is needed.
 Q=rref_null(basis(S)+basis(B),6,ff);U=prims(Q)
 ninf=dinfs(S,U)
 no,non=checks_aff(lambda t:dchecks([u+t*v for u,v in zip(B,S)],U),7,ff)
 # One seeded proper host among the first four. Omit the other r,
 # retain its true four-hull (X-h)K_r.
 H=[-h*u+v for u,v in zip(S+[ff.zero],[ff.zero]+S)]
 Q=rref_null(basis(Z)+[H],6,ff);U=prims(Q)
 G=bezrows(B,S,ff)
 W=[[-h*u+v for u,v in zip(row+[ff.zero],[ff.zero]+row)] for row in G]
 kproj=[[dot(row+[ff.zero],q) for q in Q] for row in W]
 assert not any(kproj[-1]) and any(kproj[-2])
 kproj.pop()
 hinf=dinfs(W[-1],U,kproj[-1])
 def hcase(r):
  D=[at([v[k] for v in W],r) for k in range(5)]
  k=[at([v[j] for v in kproj],r) for j in range(3)]
  return D,k
 hos,hon=checks_aff(lambda r:dchecks(hcase(r)[0],U,hcase(r)[1]),29,ff)
 # Fourth proper host seedless. Necessarily Z_h(r)=0, and the
 # actual affine coefficient of its paid primitive vanishes at h.
 # Test all signed minors modulo that univariate polynomial.
 z0=Z[:]
 Q=rref_null([H],6,ff);U=prims(Q)
 def scheck(K):
  cols=[[dot(q,[ff.zero]*i+K+[ff.zero]*(2-i)) for q in Q] for i in range(3)]
  cols.append([sum(K[i]*U[i][j] for i in range(4)) for j in range(5)])
  out=[]
  for rows in combinations(range(5),4):
   r=ff.zero
   for pm in permutations(range(4)):
    t=ff.one
    for j,l in enumerate(pm):t*=cols[j][rows[l]]
    r+=(-1)**sum(pm[i]>pm[j] for i in range(4) for j in range(i+1,4))*t
   out.append(r)
  return out
 assert len(Z)==5
 sinf=(not Z[-1] and not any(scheck(G[-1])))
 vals=[scheck([at([rg[k] for rg in G],ff.c(r)) for k in range(4)]) for r in range(13)]
 for f in zip(*vals):z0=gcd(z0,interpol_pol(list(f),ff))
 return (ninf,len(no)-1,hinf,len(hos)-1,bool(sinf),len(z0)-1), (no,hos,z0,hcase,dchecks,non,hon)

def exceptional_third(K,d,b,ff):
 # The only common finite root has K leading and constant terms units,
 # so fourth d and all three remaining true clocks stay finite.
 assert K[0] and K[-1] and d
 H=pdiv(K,d)
 S=[ff.c(v) for v in Scoef]
 ell=ff.c(b-1)
 assert len(H)==4 and H[-1]
 rows=[(rem(x,H)+[ff.zero]*3)[:3] for x in (S,[ff.zero]+S)]
 L=[rows[0][i]*rows[1][j]-rows[0][j]*rows[1][i]
    for i,j in ((1,2),(2,0),(0,1))]
 assert any(L)
 forms=[]
 for j in (0,1):
  v=[]
  for z in range(3):
   r=ff.c(z)
   A=[H[1]+r*H[2]+r*r*H[3],H[2]+r*H[3],H[3]]
   G=[ff.zero]*7
   for k,c in enumerate(A):
    i=k+j+2;u=c/i;G[i]+=ell*u;G[i+1]+=u
   v.append(dot((rem(G,H)+[ff.zero]*3)[:3],L))
  forms.append(interpol_pol(v,ff))
 assert len(gcd(gcd(H,forms[0]),forms[1]))==1
 return tuple(tuple(int(z.as_expr())%p for z in row) for row in (H,*forms))

def check_sole_local_marker(frames):
 counts=Counter(); exceptional=[]
 for tag,a,marks,b,P,B3 in sorted(frames):
  B=Poly(sum(v*X**i for i,v in enumerate(B3)),X,modulus=p)
  assert B.degree()==3 and all(B.eval(y) for y in (1,b,*RR))
  assert all(P[0]==0 and sum(c*pow(1-y,i,p) for i,c in enumerate(P))%p for y in RR)
  # Factoring a squarefree part suffices: every possible residue root
  # is in the residue field of some monic irreducible factor below.
  for g,_ in B.factor_list()[1]:
   ff=Place(g); counts[tag,g.degree()]+=1
   for which in (0,1):
    out,_=quartic_marker(a,b,P,ff,which)
    assert out==([0,0],0,[0,0],0,False,0),(tag,a,marks,b,g,which,out)
   inf,f,cases,ck=quintic_marker(b,P,ff)
   assert inf==[0,0] and f
   if len(f)==1:continue
   assert (a,marks,b,g,len(f))==(717,(639,938),1201,Poly(X-504,X,modulus=p),2)
   r=-f[0]; assert r==ff.c(1163)
   K,k=cases(r)
   for D,forms in ck(K,k):
    d=gcd(gcd(gcd(D,forms[0]),forms[1]),forms[2])
    assert d[-1]==ff.one and len(d)==2
   # The exact common fourth root, not merely one resultant root.
   D,forms=ck(K,k)[0]
   d=-gcd(gcd(gcd(D,forms[0]),forms[1]),forms[2])[0]
   assert d==ff.c(1242)
   exceptional.append(exceptional_third(K,d,b,ff))
 assert sorted(counts.items())==[((0,1),12),((0,2),9),((0,3),10),
                                 ((1,1),18),((1,2),15),((1,3),14)]
 assert exceptional==[((250,325,159,1180),(368,457,380),(71,588,211))]
 print("length-two sole-local marker: 20 mixed + 30 both-raw frames;",
       "78 residue factors; both quartics and both projective charts pass")
 print("quintic: exceptional (Y10,r,d)=(504,1163,1242); true-third gcd 1:",
       exceptional[0])


def numerical_complementary_marker(P, b):
    """The same quintic on the two actual numerical-zero reciprocal roles."""
    def reduce(c):
        n,d=c.as_numer_denom()
        return int(n)*pow(int(d)%p,-1,p)%p

    model=[reduce(P.nth(i)) for i in range(6)]
    D=Poly(sum(c*X**i for i,c in enumerate(Scoef)),X,modulus=p)
    assert tuple(y for y in range(p) if not D.eval(y))==RR
    def value(y):
        den=(1-y)**2*int(D.diff().eval(y))
        return y*y*(5-6*y+2*y*y)*sum(c*pow(1-y,i,p) for i,c in enumerate(model))*pow(den%p,-1,p)%p

    B3=Poly(0,X,modulus=p)
    for y in RR[:4]:
        q=Poly(1,X,modulus=p)
        for z in RR[:4]:
            if z!=y:q*=Poly(X-z,X,modulus=p)
        B3+=q*(value(y)*pow(int(q.eval(y))%p,-1,p)%p)
    assert B3.degree()==3 and int(B3.eval(RR[4]))%p==value(RR[4])
    factors=B3.factor_list()[1]
    assert all(g.degree()==n==1 for g,n in factors)
    assert sorted(-int(g.nth(0))%p for g,_ in factors)==[6,936,1239]
    poles=[]
    for c in RR[:2]:
        v=(c-pow(2,-1,p))**2%p
        assert (528*v*v-120*v+5)%p==0 and b.degree()==1
        beta=(reduce(b.nth(0))+v*reduce(b.nth(1)))%p
        assert beta not in (0,1,*RR) and all(B3.eval(t) for t in (1,beta,*RR))
        poles.append(beta)
        for g,_ in factors:
            ff=Place(g)
            inf,f,_,_=quintic_marker(beta,model,ff)
            assert inf==[0,0] and f==[ff.one]
    assert poles==[316,656]
    print("Numerical-zero length-two complementary:",poles,6,"finite/infinite gcds")
