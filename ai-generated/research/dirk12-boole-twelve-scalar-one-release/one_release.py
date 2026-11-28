from fractions import Fraction as Q
from itertools import combinations,permutations
from math import prod,isqrt,gcd,factorial
from collections import Counter
from functools import cache
from pathlib import Path
import json,sys
from hashlib import sha256
from mesh_base import poly, weights, mode, passed, paid
def integral(v):
 return sum(q/Q(i+1) for i,q in enumerate(v))
def solve3(X,B0,B1):
 R=[list(row)+[a,b] for row,a,b in zip(X,B0,B1,strict=True)]
 for i in range(3):
  j=next(k for k in range(i,3) if R[k][i])
  R[i],R[j]=R[j],R[i]; R[i]=[x/R[i][i] for x in R[i]]
  for j in range(3):
   if i!=j: R[j]=[x-R[j][i]*y for x,y in zip(R[j],R[i],strict=True)]
 return [r[-2:] for r in R]
def roots(a,b,c):
 if not a:
  return {-c/b} if b else (set() if c else None)
 d=b*b-4*a*c
 if d<0:return set()
 x,y=map(isqrt,(d.numerator,d.denominator))
 if x*x!=d.numerator or y*y!=d.denominator:return set()
 z=Q(x,y)
 return {(-b+z)/(2*a),(-b-z)/(2*a)}
@cache
def thirdroots(p,q,r,h1,h2):
 a,b,c=1-p,1-q,1-r
 m=[[u**k for u in (a,b,c)] for k in (1,2,3)]
 u,v,l=solve3(m,[c*c/2,c**3/3,c**4/4],[Q(0),Q(1),3*c/2])
 return roots(l[1],h1*u[1]+h2*v[1]+l[0]-c/2,h1*u[0]+h2*v[0])
rr=json.load(open(sys.argv[1])); X=set(map(Q,rr['x']))|{Q(0)}
copies=(Q(2,3),Q(1,2),Q(1,3))
N=sorted(X-{Q(0),Q(1),*copies}); counter=Counter(); rows=set(); families=[]
for take in combinations(N,2):
 U=X-set(take); assert len(U)==11
 # If the base already integrates the nodal polynomial to zero,
 # the moving node gets a zero weight at every distinct position.
 if not integral(poly(U)):
  counter['base already exact']+=1
  continue
 V=sorted(set(N)-set(take)); W={q:poly(x for x in U if x!=q) for q in V}
 W={q:(integral([Q(0)]+v)/(q-1),-integral(v)/(q-1)) for q,v in W.items()}
 for p,q,r in permutations(V,3):
  h1=(1-p)**3/6
  for h2 in mode(1-p,1-q):
   H=thirdroots(p,q,r,h1,h2)
   if H is None:
    families.append((take,p,q,r,h1,h2,None));continue
   for h3 in H:
    counter['rational third residual target']+=1
    alpha,beta=[h1*wp*(q-r)/(q-p)+h2*wq*(r-p)/(q-p)-h3*wr for wp,wq,wr in zip(W[p],W[q],W[r])]
    if not beta:
     if not alpha:families.append((take,p,q,r,h1,h2,h3))
     continue
    t=-alpha/beta
    if t in U:continue
    weights12=weights(U|{t})
    counter['distinct position']+=1
    if not all(weights12.values()):counter['zero scalar']+=1;continue
    R=(tuple(sorted(U|{t})),p,q,r,h1,h2,h3)
    if R in rows:continue
    v=[v for v in R[0] if v not in (0,1)]
    gs={z:1/(z*prod(z-x for x in v if x!=z)) for z in v}
    z1=weights12[p]*h1/gs[p]; z2=weights12[q]*h2/gs[q]
    b=(z2-z1)/(q-p); a=z1-b*p
    G={z:(a+b*z)*gs[z] for z in v}; G[Q(1)]=Q(0)
    assert G[r]==weights12[r]*h3 and passed((Q(1),p,q,r),G,weights12)
    rows.add(R); counter['strict third actual']+=1
    fit1=weights12[p]*(1-p)/(2*weights12[Q(1)])
    if all(paid(x) for x in weights12.values()):counter['paid scalar']+=1
    if paid(fit1):counter['paid first tap']+=1
    counter['rational complex moving']+=int(t.denominator>100)
expected={'rational third residual target':5932,'distinct position':5754,
          'strict third actual':5412,'rational complex moving':4414,
          'zero scalar':180,'base already exact':4}
assert dict(counter)==expected and not families
print('fixed early, one moving ordinary:', dict(counter))
print('paid scalar rules, paid first taps, free symbolic families:',
      counter['paid scalar'],counter['paid first tap'],len(families))
data=json.dumps([[list(map(str,R[0])),*map(str,R[1:])] for R in sorted(rows)],separators=(',',':'))+'\n'
print('sorted rational survivor SHA-256:',sha256(data.encode()).hexdigest())
if len(sys.argv)>2:Path(sys.argv[2]).write_text(data)
