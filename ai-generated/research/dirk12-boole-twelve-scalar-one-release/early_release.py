"""Exact moving-clock roots when the moved clock is in the first three bodies."""
from collections import Counter
from functools import cache
from itertools import combinations,permutations
from fractions import Fraction as Q
from math import prod, gcd, factorial
from pathlib import Path
from sys import argv
import json
from sympy.polys.fields import field
from sympy.polys.domains import QQ
from mesh_base import poly, weights, passed, paid
K,t=field('t',QQ)
f=lambda a:K(a.numerator)/a.denominator
def integr(v):
 return sum(q/Q(i+1) for i,q in enumerate(v))
def depth3(ys,hs):
 a,b,c=ys; h=hs[2]
 m=(c**2/2,c**3/3+h,c**4/4+3*c*h/2)
 q=K.zero
 for i in range(3):
  j,l=[j for j in range(3) if j!=i]
  yi,yj,yl=ys[i],ys[j],ys[l]
  q+=(hs[i]/yi)*(yj*yl*m[0]-(yj+yl)*m[1]+m[2])/((yi-yj)*(yi-yl))
 return q-c*h/2
def roots(q):
 if not q:return None
 F=q.numer
 fac=F.factor_list()[1]
 rr=set()
 for p,e in fac:
  if p.degree()==1:rr.add(-Q(str(p.get((0,),0)))/Q(str(p[(1,)])))
 return rr
C=Counter(); SEEN=set(); FAMILY=[]
h=json.load(open(argv[1]));X=set(map(Q,h['x']))|{Q(0)}
copies=(Q(2,3),Q(1,2),Q(1,3))
N=sorted(X-{Q(0),Q(1),*copies})
for take in combinations(N,2):
 U=X-set(take); ip=integr(poly(U))
 if not ip: C['base already exact']+=1;continue
 T=sorted(set(N)-set(take)); RF={}
 for p in T:
  pol=poly(x for x in U if x!=p)
  RF[p]=(f(integr([Q(0)]+pol))-t*f(integr(pol)))/f(p-1)
 RF[None]=f(ip)/(t-1)
 for lp,lq in permutations(T,2):
  for pos in range(3):
   labels=[lp,lq];labels.insert(pos,None)
   xs=[t if z is None else f(z) for z in labels]; ys=[1-z for z in xs]
   h1=ys[0]**3/6
   phases=[(ys[1]**3/6,None)]
   if pos==2:
    if labels[1]==2-labels[0] or labels[1]==2*labels[0]-1:
     phases.append((ys[1]*ys[0]**2/6,None))
   else:
    for rel in (ys[1]+ys[0],ys[1]-2*ys[0]):
     assert rel and rel.numer.degree()==1
     phases.append((ys[1]*ys[0]**2/6,next(iter(roots(rel)))))
   for h2,t0 in phases:
    # First two cofactor values interpolate the same global linear function.
    h3=(h1*RF[labels[0]]*(xs[1]-xs[2])+h2*RF[labels[1]]*(xs[2]-xs[0]))/((xs[1]-xs[0])*RF[labels[2]])
    if t0 is None:
     eq=depth3(ys,[h1,h2,h3])
     TX=roots(eq)
     if TX is None:
      FAMILY.append((take,tuple(labels),h2==ys[1]**3/6));continue
    else:TX={t0}
    for q in TX:
     if q in U: C['fixed collision']+=1;continue
     XY=tuple(sorted(U|{q})); W=weights(XY)
     if not all(W.values()):C['zero scalar']+=1;continue
     r=[q if z is None else z for z in labels]
     v=[]
     for el in (h1,h2,h3):
      def ev(p):return sum(Q(str(a))*q**j for (j,),a in p.items())
      v.append(ev(el.numer)/ev(el.denom))
     before=[z for z in XY if z not in (0,1)];g={z:1/(z*prod(z-v for v in before if z!=v)) for z in before}
     a,b=(W[z]*hh/g[z] for z,hh in zip(r[:2],v[:2],strict=True));m=(b-a)/(r[1]-r[0]);n=a-m*r[0]
     G={z:(n+m*z)*g[z] for z in before};G[Q(1)]=Q(0)
     if not passed((Q(1),*r),G,W):
      if t0 is None:raise AssertionError((q,labels,v))
      C['nontrapezoidal third fails']+=1;continue
     row=(XY,*r,*v)
     if row in SEEN: continue
     SEEN.add(row);C['live early candidate']+=1
     z=r[0]
     C['paid first tap']+=int(paid(W[z]*(1-z)/(2*W[Q(1)])))
     C['paid scalar']+=int(all(paid(w)for w in W.values()))
expected={'fixed collision':4128,'nontrapezoidal third fails':2170,'live early candidate':2114,
          'zero scalar':104,'base already exact':4,'paid first tap':1,'paid scalar':0}
assert dict(C)==expected and len(FAMILY)==34
print('early moving clock counters:',sorted(C.items()),'raw free families',len(FAMILY))
fam=sorted(set(FAMILY),key=str);assert len(fam)==32
print('distinct free families:',len(fam))
Path(argv[2]).write_text(json.dumps([[list(map(str,t)),[str(x) if x is not None else None for x in lab],mode]for t,lab,mode in fam],separators=(',',':'))+'\n')
if len(argv)>3:
 Path(argv[3]).write_text(json.dumps([[list(map(str,z[0])),*map(str,z[1:])]for z in sorted(SEEN)],separators=(',',':'))+'\n')
