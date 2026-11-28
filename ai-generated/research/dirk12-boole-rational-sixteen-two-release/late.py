"""Exact 11-site two ordinary releases, both occurring after the first three."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import isqrt,prod
from typing import NamedTuple
from pathlib import Path
from collections import Counter
from functools import cache
import json,sys
from mesh import poly,weights,mode,passed
I=lambda u:sum(p/Q(k+1) for k,p in enumerate(u))
def add(a,b):return tuple(x+y for x,y in zip(a,b,strict=True))
def scale(a,q):return tuple(x*q for x in a)
def sub(a,b):return add(a,scale(b,-1))
def value(a,z):return a[0]+a[1]*z
def lin0(r):
 a,b=r
 return {-a/b} if b else (set() if a else None)
def roots(a,b,c):
 if not a:return lin0((c,b))
 M=b*b-4*a*c
 if M<0:return set()
 x,y=map(isqrt,(M.numerator,M.denominator))
 if x*x!=M.numerator or y*y!=M.denominator:return set()
 z=Q(x,y)
 return {(-b+z)/(2*a),(-b-z)/(2*a)}
@cache
def third_roots(a,b,c,h1,h2):
 # K reads of y,y²,y³. Interpolate G_j/(w_j y_j) from first two
 # fixed values and the prospective third read h, using one affine variable.
 x=(a,b,c); hs=((h1,Q(0)),(h2,Q(0)),(Q(0),Q(1)))
 m=( (c*c/2,0),(c**3/3,1),(c**4/4,3*c/2) )
 lam=[(Q(0),Q(0)) for _ in range(3)]
 for i,y in enumerate(x):
  u,v=[a for k,a in enumerate(x) if k!=i]
  s=y*(y-u)*(y-v)
  for k,q in enumerate((u*v,-(u+v),1)):lam[k]=add(lam[k],scale(hs[i],q/s))
 pm=[sum(a[i]*b[j] for a,b in zip(lam,m) for i in range(2) for j in range(2) if i+j==k)for k in range(3)]
 pm[1]-=c/2
 return roots(*pm[::-1])
copies=(Q(2,3),Q(1,2),Q(1,3)); pins={Q(0),Q(1),*copies}; C=Counter(); OPEN=[]; ROWS=set()
B=set()
for name in sys.argv[1:3]:
 J=json.load(open(name));B|=set(map(Q,J['x']))
for S in combinations(sorted(B-pins),4):
 U=pins|set(S);P=poly(U);J=[I([Q(0)]*j+P) for j in range(3)];C['fixed supports']+=1
 if J[0]: e=(Q(0),Q(1));p=(-J[2]/J[0],J[1]/J[0])
 elif J[1]:e=(J[2]/J[1],Q(0));p=(Q(0),Q(1))
 elif J[2]:C['no quadrature family']+=1;continue
 else:OPEN.append((S,'two scalar parameters'));continue
 w={}
 for x in S:
  V=poly(z for z in U if z!=x)
  q=[I([Q(0)]*j+V)for j in range(3)]
  w[x]=scale(add((q[2],Q(0)),add(scale(e,-q[1]),scale(p,q[0]))),1/(x-1))
 for a,b,c in permutations(S,3):
  ya,yb,yc=1-a,1-b,1-c
  h1=ya**3/6
  for h2 in set(mode(ya,yb)):
   U2=sub(scale(w[a],h1),scale(w[b],h2))
   P2=lin0(U2)
   if P2 is not None and not P2: continue
   T=third_roots(ya,yb,yc,h1,h2)
   if T is None:
    if P2 is None:OPEN.append((S,'all early free',a,b,c,h1,h2))
    else:OPEN.append((S,'fixed scalar but arbitrary h3',a,b,c,h1,h2,sorted(P2)))
    continue
   for h3 in T:
    P3=lin0(sub(scale(w[a],h1),scale(w[c],h3)))
    if P2 is None and P3 is None: OPEN.append((S,'all scalar free',a,b,c,h1,h2,h3));continue
    Qv=P2 if P3 is None else (P3 if P2 is None else P2&P3)
    for z in Qv:
     xs=roots(Q(1),-value(e,z),value(p,z))
     if len(xs)!=2 or xs & U: continue
     X=tuple(sorted(U|xs)); W=weights(X)
     if not all(W.values()):continue
     V=set(X)-{0,1}; g={x:1/(x*prod(x-t for t in V if x!=t))for x in V}
     g[Q(1)]=Q(0);alpha=h1*W[a]/g[a]
     G={x:q*alpha for x,q in g.items()}
     assert G[b]==W[b]*h2 and G[c]==W[c]*h3
     assert passed((Q(1),a,b),G,W) and passed((Q(1),a,b,c),G,W)
     ROWS.add((X,a,b,c,alpha));print('FIRST-THREE SURVIVOR:',X,a,b,c,alpha,flush=True)
assert dict(C)=={'fixed supports':126} and not OPEN and len(ROWS)==6
print('fixed supports and events:',dict(C),'free exceptions',len(OPEN),'literal early survivors',len(ROWS))
print('free exceptions',OPEN)
Path(sys.argv[3]).write_text(json.dumps([[list(map(str,r[0])),*map(str,r[1:])]for r in sorted(ROWS)],separators=(',',':'))+'\n')
