"""All rational two-release cases with a variable clock among the first three."""
from fractions import Fraction as Q
from itertools import combinations, permutations
from collections import Counter
from math import prod
from pathlib import Path
from sys import argv
import json
from symbolic import K,t,f,integr,depth3,roots
from mesh import poly,weights,passed
vg=lambda a,z: sum(Q(str(v))*z**j for (j,),v in a.items())
def at(a,z):return vg(a.numer,z)/vg(a.denom,z)
copies=(Q(2,3),Q(1,2),Q(1,3)); pins={Q(0),Q(1),*copies}; C=Counter(); cases=set(); exceptional=[]
B=set()
for obj in argv[1:]:
 J=json.load(open(obj));B|=set(map(Q,J['x']))
for S in combinations(sorted(B-pins),4):
 U=tuple(sorted(pins|set(S))); P=poly(U); js=[integr([0]*k+P)for k in range(3)];j0,j1,j2=map(f,js)
 C['fixed meshes']+=1
 if js[0]*js[2]==js[1]**2:
  exceptional.append((U,'scalar Mobius degeneracy',js));continue
 u=(j1*t-j2)/(j0*t-j1)
 RF={'t':(j1-u*j0)/(t-1),'u':(j1-t*j0)/(u-1)}
 Xs={'t':t,'u':u}
 for z in S:
  q=poly(v for v in U if v!=z); r=list(map(f,[integr([0]*k+q)for k in range(3)])); Xs[z]=f(z)
  RF[z]=(r[2]-(t+u)*r[1]+t*u*r[0])/f(z-1)
 if any(not z for z in RF.values()):C['identical zero score']+=1;continue
 for lab in permutations((*S,'t','u'),3):
  if 't' not in lab:continue
  if 'u' in lab and lab.index('u')<lab.index('t'):continue
  a,b,c=lab; ys=[1-Xs[z]for z in lab]; y1,y2,y3=ys; h1=y1**3/6
  phases=[(y2**3/6,None)]
  for d in (y2+y1,y2-2*y1):
   target=roots(d)
   if target is None:phases.append((y2*y1*y1/6,None))
   else:
    phases.extend((y2*y1*y1/6,z) for z in target)
  for h2,forced in phases:
   hdiff=h1*RF[a]-h2*RF[b]
   if forced is None:
    S2=roots(hdiff)
    if S2 is not None and not S2:continue
    if S2 is None:
     h3=h1*RF[a]/RF[c]
     E3=depth3(ys,[h1,h2,h3]);S2=roots(E3)
     if S2 is None:
      exceptional.append((U,'free early shape',lab,str(h2)));continue
   else:S2={forced}
   for z in S2:
    try:
     v=at(u,z)
     row=[at(Xs[i],z)for i in lab]
    except ZeroDivisionError:
     C['pole']+=1;continue
    J=set(U)|{z,v}
    if len(J)!=11:C['collision']+=1;continue
    J=tuple(sorted(J)); W=weights(J)
    if not all(W.values()):continue
    body=set(J)-{0,1};g={s:1/(s*prod(s-r for r in body if r!=s))for s in body}
    k=W[row[0]]*(1-row[0])**3/6/g[row[0]]
    G={s:k*g[s]for s in body};G[Q(1)]=Q(0)
    ar=(Q(1),*row)
    if not passed(ar[:-1],G,W) or not passed(ar,G,W):continue
    X=(J,*row,k)
    if X not in cases:
     cases.add(X);print('EXACT THREE ROWS',X,flush=True)
assert dict(C)=={'fixed meshes':126,'collision':5254} and not cases and not exceptional
print('total',dict(C),'candidates',len(cases),'free/special',len(exceptional))
print('free/special witnesses',exceptional)
