"""True square-numerator constraints in the monic late-site rings. Physical denominators are named explicitly."""
from pathlib import Path
import sys,json
from fractions import Fraction
from itertools import combinations
from math import lcm,prod
from functools import lru_cache
from flint import fmpz_mpoly_ctx as ZZ
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D.parent/'sdirk-eight-depth-eight-long-prefix-mass-calibration'))
from prefix import data,mul,many,mu,sc,digest
K=ZZ.get(('g','v','x'))
def det(M):
 (a,b,c),(d,e,f),(g,h,i)=M;return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def rem(z,L):
 d=len(L)-1;p=list(z)
 while len(p)>d:
  y=p.pop();s=len(p)-d
  for i in range(d):p[s+i]-=y*L[i]
 return p+[0]*(d-len(p))
def cols(j):
 (g,v,x,a,q,b,rh,rq),ys,la,k,f,frames=data();mm,_,_,missing=frames[j-5]
 eb=[q*y for y in ys];lt=[a,b,*[q*t for t in la[:j-5]]];Q3=many([[-t,1]for t in eb]);L=many([[-t,1]for t in lt]);dd=mul(Q3,L);om=[t*q**i for i,t in enumerate(mm)]+[q**(j-3)*missing]
 A=[sum((dd[i]*om[i-1-l]for i in range(l+1,j+1)),0)for l in range(j)];n=len(lt)
 fm=[q**i*mu(mm,[0]*i+f)for i in range(n)];E=[sum((L[i]*fm[i-h-1]for i in range(h+1,n+1)),0)for h in range(n)]
 ff=mul(f,f);s=mu(mm,ff);top=[0]*(n-1)+[s]
 if n==4:top[-2]=q*mu(mm,[0]+ff)+L[-2]*s
 P=rem(A,L);V=rem([0]+P,L);ker=rem(mul(rem(Q3,L),rem(mul(E,E),L)),L);t=rem(mul(P,top),L)
 return q,[P,V,[u-v for u,v in zip(ker,t)]]
def extract(p,q):
 n=0
 while True:
  z=[divmod(a,q)for a in p]
  if any(not b.is_zero()for a,b in z):return p,n
  p=[a for a,b in z];n+=1
def primitive(w):
 d=w.to_dict();de=lcm(*(int(y.denominator)for y in d.values()));f=K.from_dict({ij:int(v*de)for ij,v in d.items()});ct=int(f.content());return f//ct,Fraction(ct,de)
def fields():
 g,v,x=K.gens();qraw=data()[0][4];q,_=primitive(qraw);return g,v,(-1-2*v+v*v),(v**3-4*v*v-v+2),q
@lru_cache(None)
def build():
 gg,vv,eta,kap,unitq=fields();pts=[];out=[]
 for j in (6,7):
  q,M=cols(j);res=[extract(c,q)for c in M];M,ns=zip(*res);assert ns==((3,3,2)if j==6 else(3,4,4));row=[]
  for i,ix in enumerate(combinations(range(j-3),3)):
   r=det([[M[t][h]for t in range(3)]for h in ix]);P,s=primitive(r);factors=P.factor()[1]
   known=gg**3*eta*kap*unitq**(2 if (j,ix)==(7,(0,2,3))else 1);v,rz=divmod(P,known);assert rz.is_zero()
   fz=[(z,m)for z,m in factors if z.degrees()[2]>0 and z.degrees()!=(10,6,1)];parts=prod((z**m for z,m in fz),start=K.constant(1));unit,zero=divmod(v,parts);assert zero.is_zero()and unit in [-1,1]
   meta=[j,list(ix),list(ns),list(map(int,P.degrees())),str(s),[[list(map(int,z.degrees())),len(z.to_dict()),digest(z)]for z,n in fz]];row.append(meta);pts.append((j,ix,ns,P,s,[z for z,n in fz]))
  out.extend(row)
 return pts,out
if __name__=='__main__':
 p,i=build();print(json.dumps(i,separators=(',',':')))
