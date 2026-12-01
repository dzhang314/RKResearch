"""Exact positive-slope Newton polygons and primitive-element field extensions on the formal zero-diagonal fibre."""
from pathlib import Path
import sys
R=Path(__file__).resolve().parent
sys.path.insert(0,str(R.parent/'sdirk-eight-depth-nine-source-affine-projection-at-infinity'))
from jets import *
from flint import fmpz_poly
from collections import defaultdict
from math import gcd,lcm
from time import monotonic
t0=monotonic()
def tp(x):return (x.numer(),x.denom())
def clean(a):
 while a and a[-1].is_zero():a.pop()
 return a
def rem(f,g,K):
 f=clean(f.copy());g=clean(g.copy());ix=K.inv(g[-1])
 while len(f)>=len(g):
  q=K.mul(ix,f[-1]);s=len(f)-len(g)
  for j,h in enumerate(g):f[s+j]-=K.mul(q,h)
  clean(f)
 return f
def pgcd(f,g,K):
 while g:f,g=g,rem(f,g,K)
 q=K.inv(f[-1]);return [K.mul(k,q)for k in f]
def fieldfaces(K,pp):
 # pp = polynomial in a new variable with coefficients in QQ[oldtheta]; return all
 # irreducible root orbits, lifted old generator, new root and multiplicity.
 pp=clean(pp[:]);M=K.M;C=fmpz_mpoly_ctx.get(('x','z'));X,Z=C.gens();den=lcm(*(int(q.denom())for q in pp));mden=int(M.denom())
 def pol(q):return sum(int(v)*Z**i for i,v in enumerate(q.numer()))
 mm=pol(M);nr=[(den//int(q.denom()))*pol(q)for q in pp];deg=len(pp)-1
 for h in range(1,16):
  F=sum(c*(X-h*Z)**i for i,c in enumerate(nr));R0=mm.resultant(F,1);T=R0.to_dict();P=fmpz_poly([T.get((i,0),0)for i in range(R0.degrees()[0]+1)])
  assert P.degree()==M.degree()*deg
  rs=[];failed=False
  for G,e in P.factor()[1]:
   dst=Coef(G);xx=Q([0,1])%dst.M;fs=F.to_dict();mg=M.degree()
   A=[dst(M[i])for i in range(mg+1)];B=[Q([fmpq(fs.get((i,j),0))for i in range(F.degrees()[0]+1)])%dst.M for j in range(F.degrees()[1]+1)]
   H=pgcd(A,clean(B),dst)
   if len(H)!=2:failed=True;break
   old=-H[0];y=(xx-h*old)%dst.M
   assert _ev(M,old,dst).is_zero()
   rs.append((G,old,y,e))
  if not failed:
   assert sum(g.degree()*e for g,_,_,e in rs)==M.degree()*deg
   return rs
 raise ValueError('primitive field failure')
def _ev(P,z,K):
 x=K(0)
 for c in reversed(list(P)):x=K.mul(x,z)+K(c)
 return x
def copy(k,x,T):return _ev(k,x,T)
def reb(a,x,T):return {i:copy(z,x,T)for i,z in a.items()}
def subst(A,base,K,r=1,d=1): # A is (i,j)->coef. t=w^d, v=base+w^r y
 out={}
 for (i,j),z in A.items():
  x=K(1)
  for b in range(j,-1,-1):
   k=(i*d+r*b,b);out[k]=out.get(k,K(0))+comb(j,b)*K.mul(x,z);x=K.mul(x,base)
 out={ij:z for ij,z in out.items()if not z.is_zero()};m=min(i for i,j in out);return m,{(i-m,j):z for (i,j),z in out.items()}
def edges(A):
 mids={}
 for i,j in A:mids[j]=min(mids.get(j,1000000),i)
 H=[]
 for x in sorted(mids.items()):
  while len(H)>1 and (H[-1][1]-H[-2][1])*(x[0]-H[-2][0]) >= (x[1]-H[-2][1])*(H[-1][0]-H[-2][0]):H.pop()
  H.append(x)
 return [(Fraction(a[1]-b[1],b[0]-a[0]),a[0],b[0])for a,b in zip(H,H[1:])if a[1]>b[1]]
def init(A,K, skip=0):
 d=max(j for(i,j)in A if i==0);return [A.get((0,j),K(0))for j in range(skip,d+1)]
def start(S,tag=False):
 K=Coef(Z([-1,-2,1]));u=Q([0,1]);A={(i,j):K((Q([a[i],b[i]])))for j,(a,b)in enumerate(zip(*S)) for i in range(43)};A={k:v for k,v in A.items()if not v.is_zero()}
 # original c first find all V0 in full constant polynomial
 for G,U,c,e in fieldfaces(K,init(A,K)):
  dst=Coef(G);Ac=reb(A,U,dst);gconst=dst(1);vseed={0:c}
  yield from descend(Ac,dst,U,1,vseed,c,e,0,[],tag)
def descend(S,K,u,ram,vs,c,m,t0,records,tag=False):
 # S(t,y), y0=c: S has m roots limiting to c. physical V=sum vs_i t^i
 # including fixed c*t^t0.
 _,Q0=subst(S,c,K,0);ed=edges(Q0)
 assert sum(j-i for sl,i,j in ed)==m,(ram,m,ed)
 for frac,js,je in ed:
  r,d=frac.numerator,frac.denominator;val,B=subst(Q0,K(0),K,r,d);fac=init(B,K,js);assert len(fac)==1+je-js
  for G,x,yy,e in fieldfaces(K,fac):
   KK=Coef(G);U=copy(u,x,KK);Snew=reb(B,x,KK);vnew={a*d:copy(q,x,KK)for a,q in vs.items()};k0=t0*d+r;vnew[k0]=yy;bb=records+[(str(frac),G.degree(),e)]
   if e==1:
    if tag:print('simple leaf',ram*d,bb,flush=True)
    yield KK,U,ram*d,vnew,k0,yy,Snew,bb
   else:yield from descend(Snew,KK,U,ram*d,vnew,yy,e,k0,bb,tag)
