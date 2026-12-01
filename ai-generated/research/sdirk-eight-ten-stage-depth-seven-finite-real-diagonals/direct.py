"""Independent raw homogeneous certificate: literal rooted factorials and a 3x3 Bezoutian (stdlib only)."""
import json
from functools import lru_cache
from itertools import product,combinations
from pathlib import Path
from math import prod
from fractions import Fraction as F
D=json.loads((Path(__file__).resolve().parent/'candidates.json').read_text());coeff=D['factors']
def hor(a,x):
 u=0
 for c in reversed(a):u=u*x+c
 return u
@lru_cache(None)
def raw(w):
 # A left unary root multiplies the forest factorial by the old order;
 # grafting one clock leaf preserves the forest factorial.
 v=[(1,1,0,1)]
 for t in w:
  if t=='A':v=[h for n,r,j,s in v for h in [(n+1,n*r,j,s),(n,r,j+1,-s)]]
  if t=='C':v=[(n+1,r,j,s) for n,r,j,s in v]
 u=[0]*8
 for n,r,j,s in v:
  q,e=divmod(40320,n*r);assert not e;u[j]+=q*s
 return u
@lru_cache(None)
def pattern(slots):
 z=[]
 for flags in product([0,1],repeat=len(slots)):
  w=['A']*7
  for i,flag in zip(slots,flags):w[i]='I' if flag else 'C'
  z.append((flags,raw(''.join(w))))
 return z
def determinant(S,g):
 @lru_cache(None)
 def base(slots):return [(flags,hor(poly,g)) for flags,poly in pattern(slots)]
 def moment(mks):
  slots=tuple(i for i,_,_ in mks);return sum(q*prod(-v if bit else z for (_,v,z),bit in zip(mks,flags)) for flags,q in base(slots))
 L=moment(())
 def F(left,right):return L*moment(left+right)-moment(left)*moment(right)
 def marks(i,val,side):return (S[i]-int(side=='output'),*val)
 def detpos(aa,cc,dd):
  return aa*(cc*dd[0]-dd[1]*dd[2])
 f=[];h=[]
 for x in [0,1,-1,2]:
  u=marks(0,(x,1),'input')
  def transRight(i):return (-F((u,),(marks(i,(0,1),'output'),)),F((u,),(marks(i,(1,0),'output'),)))
  r=marks(2,transRight(2),'output');t=marks(3,transRight(3),'output');v=marks(1,(-F((marks(1,(0,1),'input'),),(t,)),F((marks(1,(1,0),'input'),),(t,))),'input')
  f.append(F((u,),(r,t)));h.append(F((u,v),(t,)))
 def cube(v):
  o,p,m,t=v;d,e=divmod(p+m-2*o,2);assert not e
  s,e=divmod(p-m,2);assert not e;c,e=divmod(t-o-4*d-2*s,6);assert not e
  return [o,s-c,d,c]
 f,h=cube(f),cube(h);B=[[0]*3 for _ in range(3)]
 for i in range(4):
  for j in range(i):
   z=f[i]*h[j]-h[i]*f[j]
   for k in range(i-j):B[i-1-k][j+k]+=z
 a,b,c=B[0];d,e,f=B[1];i,j,k=B[2];return a*(e*k-f*j)-b*(d*k-f*i)+c*(d*j-e*i)

def signs(p):
 s=[x>0 for x in p if x];return sum(u!=v for u,v in zip(s,s[1:]))
def shift1(p):
 # p(X+1), integer Taylor shift via Horner. No rational Sturm or polynomial gcd.
 a=[]
 for w in reversed(p):
  a=[v+(a[i-1] if i else 0) for i,v in enumerate(a)]+([a[-1]] if a else [0]);a[0]+=w
 return a
def roots(p):
 todo=[p];tot=splits=0
 while todo:
  q=todo.pop();v=signs(q)
  if v<2:tot+=v;continue
  assert sum(q)!=0 # no root precisely at a split point
  todo.extend([shift1(q),shift1(q[::-1])[::-1]]);splits+=1;assert splits<10000
 return tot,splits
if __name__=='__main__':
 keys=sorted(D['realCertificates'],key=lambda s:int(s[1:]));intervals=[]
 for k in keys:
  p=coeff[k];neg,ns=roots([(-1)**j*v for j,v in enumerate(p)]);pos,ps=roots(p);z=[(F(a),F(b)) for a,b in D['realCertificates'][k]['isolators']]
  assert neg==0 and pos==len(z) and all(0<a<b and hor(p,a)*hor(p,b)<0 for a,b in z);intervals.extend(z)
  print('independent two-half-line Descartes',k,neg,pos,'subdivisions',ns,ps,flush=True)
 intervals.sort();assert len(intervals)==97 and all(u[1]<v[0] for u,v in zip(intervals,intervals[1:]))
 # Each paid moment coefficient has degree at most 7 in g, each covariance at most 14.
 # Two projected homogeneous vectors have degree at most 14; the third at most 28.
 # Thus the two substituted cubics have degrees at most 42 and 56 in g, and their
 # resultant has degree at most 3*42+3*56=294. Stored products have degree <=294.
 # Values at 295 distinct original integers prove the entire original projection.
 grid=tuple(range(-147,148));values={k:[hor(p,g) for g in grid] for k,p in coeff.items()}
 for S in combinations(range(1,7),4):
  kk=''.join(map(str,S));pows=D['rawResultantFactorization'][kk];unit=D['rawResultantIntegerUnit'][kk]
  assert sum((len(coeff[k])-1)*e for k,e in pows.items())==204
  for i,g in enumerate(grid):assert determinant(S,g)==unit*prod(values[k][i]**e for k,e in pows.items()),(S,g)
  print('independent full literal integer 295-point resultant',kk,'complete',flush=True)
 print('all 4425 determinant evaluations and 97 disjoint genuine real roots checked')
