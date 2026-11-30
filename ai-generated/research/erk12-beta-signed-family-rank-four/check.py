"""Exact independent literal replay of the genuine signed-rank-four stage entrance."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-thirteen-paid-dormant'))
from head13 import q,s,X,oldhead,TT,T3,T4,tree,basis,solve,ae,size,catalog,structural_head
from fractions import Fraction as Q
from math import prod
from itertools import combinations

class Rat:
 zero=Q(0);one=Q(1)
 def from_sympy(self,x):return Q(str(x))
K=Rat();z,o=K.zero,K.one
J=[-Q(1,132),Q(5,33),-Q(10,11),Q(25,11),-Q(5,2),o]
E=Q(1,2);x=Q(3,7)
def add(A,B):
 R=[z]*max(len(A),len(B))
 for i,a in enumerate(A):R[i]+=a
 for i,a in enumerate(B):R[i]+=a
 return R
def sc(A,c):return [a*c for a in A]
def mul(A,B):
 R=[z]*(len(A)+len(B)-1)
 for i,a in enumerate(A):
  for j,b in enumerate(B):R[i+j]+=a*b
 return R
def ev(P,c):
 R=z
 for a in reversed(P):R=R*c+a
 return R
def ell(P):return sum(a/Q((i+1)*(i+2))for i,a in enumerate(P))
def nod(V):
 r=[o]
 for c in V:r=mul(r,[-c,o])
 return r
def div(P,N):
 R=list(P);d=len(N)-1;out=[z]*max(1,len(P)-d)
 assert N[-1]==1
 while len(R)>d:
  a=R.pop();k=len(R)-d;out[k]=a
  for j,b in enumerate(N[:-1]):R[k+j]-=a*b
 return out,R+[z]*max(0,d-len(R))
def dx(P):return [j*a for j,a in enumerate(P)if j]
def expr(P):return sum(a*X**j for j,a in enumerate(P))
def co(f):return [Q(str(x))for x in s.Poly(f,X).all_coeffs()[::-1]]
def inverse(P,N):return co(s.invert(expr(P),expr(N),X))
def cof(N,r):
 D,rem=div(N,[-r,o]);assert not any(rem)
 return D
G,rem=div(J,[-E,o]);assert not any(rem)
F=[z,-E,o]
R=[z]+J
q0=ell(J)/J[0]
re=cof(R,E);qe=ell(re)/ev(re,E)
lam=o

def fixture():
 fixed=[x,x+Q(1,1000)]+[Q(-i)for i in range(1,6)]
 B7=nod(fixed)
 inv=div(mul(inverse(F,G),inverse(F,G)),G)[1]
 def nu(R):return ell(R)-q0*ev(R,z)-qe*ev(R,E)
 def Lam(P):return nu(div(mul(P,inv),G)[1])+lam*ev(P,E)
 for j in range(11):
  assert Lam(mul([z]*j+[o],mul(F,F)))==ell([z]*j+[o])-q0*z**j-qe*E**j
 mom=[Lam([z]*j+B7)for j in range(8)]
 M=[[mom[i+j]for j in range(4)]for i in range(4)]
 V=solve(M,[-c for c in mom[4:]],K)+[o]
 N=mul(B7,V)
 assert all(Lam([z]*j+N)==0 for j in range(4))
 # Only rational sign tests select the real four-root orientation.
 nr=s.nroots(expr(V));box=[(Q(int(t*10**7)-1,10**7),Q(int(t*10**7)+2,10**7))for t in nr]
 assert len(box)==4 and all(ev(V,a)*ev(V,b)<0 for a,b in box)
 assert all(a[1]<b[0]for a,b in zip(box,box[1:]))
 assert all(not a<=t<=b for a,b in box for t in [z,E]+fixed)
 assert s.gcd(expr(V),expr(G))==1
 assert all(ev(F,c)*ev(G,c)*ev(dx(N),c) for c in fixed)
 rem=lambda R:div(R,V)[1]
 mm=lambda A,B:rem(mul(A,B))
 def mp(A,n):
  out=[o]
  for _ in range(n):out=mm(out,A)
  return out
 mu=[Lam([z]*j+[o])for j in range(15)]
 C=[sum(N[i+j+1]*mu[j]for j in range(len(N)-1-i))for i in range(len(N)-1)]
 W=mm(mm(C,mp(F,2)),inverse(dx(N),V));inverse(W,V)
 weights=[ev(F,c)**2*ev(C,c)/ev(dx(N),c)for c in fixed];assert all(weights)
 a,b,c=V[3],V[2],V[1]
 trace=[Q(4),-a,a*a-2*b,-a**3+3*a*b-3*c]
 def tr(R):return sum(x*y for x,y in zip(R,trace,strict=True))
 for j in range(15):
  read=sum(p*c**j/ev(F,c)**2 for p,c in zip(weights,fixed,strict=True))
  read+=tr(mm(mm(W,mp([z,o],j)),inverse(mp(F,2),V)))
  assert read==mu[j]
 print('Quartic real ordinary clock brackets:',box,flush=True)
 return fixed,weights,V,W,mm,mp,tr

def check():
 structural_head()
 clocks,w,V,tailp,mm,mp,tr=fixture()
 A=[[Q(str(x))for x in row]for row in oldhead(s.Rational(1,2))]
 S=tree(A,T4,K)
 A.append(solve([S[t]for t in T3],[x**size(t)/size(t)for t in T3],K))
 S=tree(A,T4,K)
 L={}
 Fx=ev(F,x);Gx=ev(G,x);Ge=ev(G,E)
 for t in T4:
  n=size(t)
  f=(ae(A[7],S,t,K)-E**n/n)/Ge
  g=(ae(A[8],S,t,K)-x**n/n)*Fx/Gx
  L[t]=[f,(g-f)/(x-E)**2]
  if n<=3:assert not any(L[t])
 assert len(basis(list(L.values()),[z]*len(T4),K))==2
 coeff=[]
 for j in range(1,5):coeff.append(solve(list(S.values()),[o/j if size(t)==j else z for t in T4],K))
 coeff.extend(solve(list(S.values()),[L[t][j]for t in T4],K)for j in range(2))
 for u in clocks[1:]:
  a=ev(G,u)/ev(F,u)
  wt=[u**j for j in range(1,5)]+[a,a*(u-E)**2]
  A.append([sum(a*b for a,b in zip(rr,wt,strict=True))for rr in zip(*coeff,strict=True)]+[z]*(len(A)-9))
 assert len(A)==15 and all(len(r)==j for j,r in enumerate(A))
 lam0=Q(1,7) # nonzero gauge at the fourth family value
 pm=solve([[Q(i)**j for i in (-Q(1,2),-1,Q(1,2))]for j in range(3)],
          [qe-lam0,-lam0,-lam-lam0],K)
 pp=[q0,z,z,z]+pm+[lam0]+w;assert len(pp)==15 and all(pm)
 assert qe*lam>0
 rat0=mm(G,inverse(F,V));amp=[mp([z,o],j)for j in range(1,5)]
 amp.extend([rat0,mm(rat0,mp([-E,o],2))])
 tailA=[]
 for r in zip(*coeff,strict=True):
  a=[z]*4
  for v,h in zip(r,amp,strict=True):a=add(a,sc(h,v))
  tailA.append(a)
 assert [sum(v[i]for v in tailA)for i in range(4)]==[z,o,z,z]
 full=tree(A,TT,K);C=[sum(row,z)for row in A]
 def pr(t):
  n=size(t)
  v=[z]*4
  for a,u in zip(tailA,full[t][:9],strict=True):v=add(v,sc(a,n*u))
  return v
 dp={t:[size(t)*ae(row,full,t,K)for row in A]for t in TT}
 dq={t:pr(t)for t in TT}
 for j in range(11):
  assert sum(p*c**j for p,c in zip(pp,C,strict=True))+tr(mm(tailp,mp([z,o],j)))==ell([z]*j+[o])
 for i,(a,b) in enumerate(combinations(range(7),2)):
  assert clocks[a]!=clocks[b]
 eig=[[ev(G,c)/ev(F,c),ev(G,c)/ev(F,c)*(c-E)**2,c*ev(G,c)/ev(F,c),
       c*ev(G,c)/ev(F,c)*(c-E)**2]for c in clocks[:4]]
 assert len(basis(eig,[z]*4,K))==4
 assert all(a*(c-E)**2*c==ev(J,c)for a,c in zip([ev(G,c)/ev(F,c)for c in clocks],clocks,strict=True))
 n=0;cache=set()
 for t in catalog(11):
  if any(size(u)>4 for u in t):continue
  n+=1
  k=(sum(size(u)for u in t if size(u)<=3),tuple(u for u in t if size(u)==4))
  if k in cache:continue
  cache.add(k)
  # On the rough rows, actually recompute every primitive; only the shapes
  # with the same small child sizes cannot be cached there unless paid.
  # All paid stages are pointwise honest for those primitives.
  assert all(dp[u][i]==C[i]**size(u)for u in t if size(u)<=3 for i,p in enumerate(pp)if p)
  P0=sum(p*c**k[0]*prod(dp[u][i]for u in k[1])for i,(p,c) in enumerate(zip(pp,C,strict=True)))
  P1=mp([z,o],k[0])
  for u in k[1]:P1=mm(P1,dq[u])
  assert P0+tr(mm(tailp,P1))==o/size(t)/(size(t)+1),(t,P0)
 bad=None
 for t in TT:
  if size(t)!=5:continue
  err=sum(p*v for p,v in zip(pp,dp[t],strict=True))+tr(mm(tailp,dq[t]))-o/42
  if err:
   bad=(t,err>0);break
 assert bad
 print('Signed e block determinant:',-qe*lam,
       '; actual grade-five state / with C ranks: 2 / 4.',flush=True)
 print('Independent exact literal four-root trace:',n,'rooted flats through11 with children ≤4;',
       'certified size-six unary failure:',bad,flush=True)
if __name__=="__main__":check()
