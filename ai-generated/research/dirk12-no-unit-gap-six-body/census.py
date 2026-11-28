#!/usr/bin/env python3
"""Complete all-height scalar body census when every body label and gap is a unit."""
from fractions import Fraction as Q
from itertools import combinations
from runpy import run_path
from functools import lru_cache
from pathlib import Path
from math import gcd,lcm
from collections import Counter
import json,sys,contextlib,io
base=Path(__file__).parent
D=run_path(str(base/'signed-units.py'))
F=run_path(str(base/'finite-shapes.py'))
T=D['signed_census']();unit=D['unit'];shape=F['shapes'];p0=13
@lru_cache(None)
def red(x,p):x=Q(x);return x.numerator*pow(x.denominator,-1,p)%p
def allowed(p):
    C={cs for cs,hs in shape(p)[1] if len(cs)==6 and 0 not in cs}
    T=set()
    for cs in C:
        for z in cs:
            T.add(tuple(sorted(c*pow(z,-1,p)%p for c in cs if c!=z)))
    return T
S={p:allowed(p) for p in (17,19,23,29)}
print('ratio supports',[(p,len(A)) for p,A in S.items()],flush=True)
C0={cs for cs,hs in shape(13)[1]}
assert len(C0)==2 and all(3 in cs for cs in C0)
G={r:tuple(sorted(x for x in T if red(x,13)==r)) for r in range(13)}
stats=Counter();out=[];last=[]
@lru_cache(None)
def diff(x,y):return unit(x-y)
for cs in sorted(C0):
  labels=tuple(sorted((c*pow(3,-1,13))%13 for c in cs if c!=3))
  cand=tuple(G[i] for i in labels)
  def go(xs,rest):
    if not rest:
        stats['all gap cliques']+=1
        for p,A in S.items():
            rs=tuple(sorted(red(x,p) for x in xs))
            if p==29:
                last.append((tuple(map(str,xs)),rs,rs in A))
            if rs not in A:return
            stats[f'mod {p} positive']+=1
        out.append(list(map(str,xs)))
        return
    for x in rest[0]:
        T=tuple(tuple(y for y in O if diff(x,y)) for O in rest[1:])
        if all(T):go((*xs,x),T)
  print('mod13',cs,labels,'candidate group sizes',tuple(map(len,cand)),flush=True)
  go((),cand)
  print('after shape',dict(stats),flush=True)
print('three actual inputs to final mod-29 projection',last,flush=True)
assert len(last)==3 and not out
from itertools import combinations
def field_mom(C,k,p):
    B=(1,)
    for a in C:B=tuple((u-a*v)%p for u,v in zip((0,)+B,B+(0,),strict=True))
    return sum(c*6*pow((j+k+2)*(j+k+3)*(j+k+4)*(j+k+5),-1,p) for j,c in enumerate(B))%p
for record,rs,pa in last:
    zs=[z for z in range(1,29)
          if all(not field_mom((z,*(z*x%29 for x in rs)),j,29) for j in (0,1))]
    print('last ratios',rs,'all scale roots of both offset moments mod29',zs,flush=True)
print('final',dict(stats),'possible body count',len(out),flush=True)
Path('all-unit-gap-body.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
