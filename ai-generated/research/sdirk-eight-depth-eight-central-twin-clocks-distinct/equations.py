"""Three true grade slots between the two grade-two physical accelerators."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from itertools import product
from functools import lru_cache
from math import prod
from flint import fmpz_mpoly_ctx
D=Path(__file__).resolve().parent
def load(name,p):return SourceFileLoader(name,str(p)).load_module()
q=load('centralTwinPhysicalSide',D.parent/'sdirk-eight-depth-eight-two-ended-accelerated-quadratics/model.py')
elim=load('centralTwinOriginalElim',D.parent/'sdirk-eight-depth-nine-rank-loss-three-vertical-curves/source.py')
Z=fmpz_mpoly_ctx.get(('g','u','v'));g,u,v=Z.gens()
SS=fmpz_mpoly_ctx.get(('g','S','P'));A=elim.A
def setword(ids,letters):
 w=list('NNN')
 for i,x in zip(ids,letters):w[i]=x
 return ''.join(w)
def physical():
 letters={'I':[('I',1)],'N':[('N',1)],'Y':[('C',2),('I',-1)]}
 @lru_cache(None)
 def W(st):
  return sum((a*b*c*q.central(x+y+z,g,u,v) for(x,a),(y,b),(z,c)in product(*(letters[t]for t in st))),Z.constant(0))
 MM=W('NNN');den=W('INN');assert den==W('NIN')==W('NNI')
 coeff=[W(setword([i],'Y'))for i in range(3)]
 def marked(ids):
  return sum(((-1)**sum(b)*prod(coeff[i]if t else den for i,t in zip(ids,b))*W(setword(ids,['I'if t else'Y'for t in b]))for b in product((0,1),repeat=len(ids))),Z.constant(0))
 return [MM,marked((0,1)),marked((1,2)),marked((0,2)),marked((0,1,2))]
def symmetric(raw):
 H=[raw[0],raw[1]+raw[2],raw[1]-raw[2],raw[3],raw[4]];G,S,P=SS.gens()
 for i in [2,4]:
  H[i],r=divmod(H[i],u-v);assert r.is_zero()
 out=[]
 for h in H:
  d=h.to_dict();assert all(d.get((i,k,j),0)==a for(i,j,k),a in d.items());powSum=[SS.constant(2),S]
  for j in range(2,h.degrees()[1]+1):powSum.append(S*powSum[-1]-P*powSum[-2])
  w=sum(a*G**i*P**k*(1 if j==k else powSum[j-k])for(i,j,k),a in d.items()if j>=k)
  out.append(elim.prim(w))
 assert [r.degrees()for r in out]==[(7,3,3),(17,9,9),(15,8,8),(17,9,9),(21,11,11)]
 return out
def diag(f):
 d={}
 for(i,j,k),a in f.to_dict().items():d[i,j+k]=d.get((i,j+k),0)+a
 return A.from_dict(d)
def section(c,F):
 G,S,P=SS.gens();gg,s=A.gens();tr=[sum(a*gg**i*s**j*(c*(s-c))**k for(i,j,k),a in f.to_dict().items())for f in F]
 src=[f for f,e in tr[0].gcd(tr[3]).factor()[1]if f.degrees()==(5,3)];assert len(src)==1;C=src[0];out=[];mask=[]
 for f,h in zip(F,tr):
  if (h%C).is_zero():
   z,rem=divmod(f-SS.from_dict({(i,j,0):a for(i,j),a in h.to_dict().items()}),P-c*(S-c));assert rem.is_zero();out.append(z);mask.append(1)
  else:out.append(f);mask.append(0)
 assert mask==[1,0,0,1,0];return C,out
def order0(p):return next(i for i,a in enumerate(p)if a)
def two0(f):return min(i for i,j in f.to_dict())
def prim(f):return f//f.content()
