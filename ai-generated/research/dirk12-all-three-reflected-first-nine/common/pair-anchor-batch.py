#!/usr/bin/env python3
"""Exact all-height pair-anchor coverage of up to six optional outside collapses."""
from fractions import Fraction as Q
from itertools import permutations,combinations,product
from math import gcd,lcm
from pathlib import Path
from runpy import run_path
from functools import lru_cache
from collections import Counter
import sys,json,contextlib,io
SCRIPT=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('last-clock-census.py')
old=sys.argv[:];sys.argv=[str(SCRIPT)]
try:
  with contextlib.redirect_stdout(io.StringIO()):D=run_path(str(SCRIPT))
finally:sys.argv=old
U=tuple(sorted(D['signed_census']()));unit=D['unit']
def red(x,p):
    x=Q(x);return x.numerator*pow(x.denominator,-1,p)%p
def locset(r,p,L,s):
    rc=red(r,p)
    rx=(set(),set(),set())
    for z in (s or L):
        if s:
            V={a*pow(z,-1,p)%p for a in L if a not in (z,z*rc%p)}
            assert len(V)==3
            P=(*V,0,1,rc)
            C=[(a,b) for a,b in permutations(P,2) if a in V or b in V]
        else:
            V={a*pow(z,-1,p)%p for a in L if a!=z}
            assert len(V)==4
            C=list(permutations(V,2))
        for k,w in enumerate((0,1,rc)):
            rx[k].update((a-w)*pow((b-w)%p,-1,p)%p for a,b in C if a!=w and b!=w)
    return rx
def allowed13(r,S):
    r=red(r,13)
    return tuple({(a-w)*pow((b-w)%13,-1,13)%13 for a,b in permutations(S,2)
                    if a!=w and b!=w} for w in (0,1,r))
def anchors(r,forced,opts,ids):
    P=[(13,allowed13(r,ids))]
    for p,L in forced:P.append((p,locset(r,p,L,None)))
    for p,L,V in opts:P.append((p,locset(r,p,L,V)))
    return [tuple(x for x in U if all(red(x,p) in S[k] for p,S in P)) for k in range(3)]
def individual(r,forced,opts,ids):
    # No pair can be good with six collisions only if at least three
    # actual clocks are individually good at every anchor.
    P=[]
    for p,L in forced:
        P.append((p,[{a*pow(z,-1,p)%p for a in L if a!=z} for z in L]))
    for p,L,V in opts:
        rc=red(r,p)
        P.append((p,[{a*pow(z,-1,p)%p for a in L if a not in (z,z*rc%p)} for z in V]))
    A=[tuple(x for x in U if red(x,13)==k and unit(x-r) and all(any(red(x,p) in C for C in Cs) for p,Cs in P))
        for k in ids]
    for L in combinations(A,3):
        for V in product(*L):
            if all(any(all(red(v,p) in C for v in V) for C in Cs) for p,Cs in P):
                return True,V
    return False,tuple(map(len,A))
if __name__=='__main__':
  X=json.loads(Path('released-u-ratio-primes.json').read_text())
  Y=json.loads(Path('released-u-batch-unhandled.json').read_text())
  Rq=[]
  counts=Counter()
  for rr,branches in Y.items():
      r=Q(rr);data=next(x for x in X if x['r']==rr)
      T={p:(p,L,A) for p,L,A in data['optional']}
      for A in branches:
          k=len(A['primes']);opts=[T[p] for p in A['primes']]
          V=[]
          for B in A['branches']:
              ids=B['ratios0'];z13=B['z13']
              P=anchors(r,data['forced'],opts,ids)
              if any(P):
                  V.append((z13,ids,[list(map(str,x)) for x in P]))
              elif k==6:
                  b,u=individual(r,data['forced'],opts,ids)
                  if b:V.append((z13,ids,['three individual',list(map(str,u))]))
          counts[f'tested-{k}']+=1
          if V:
              Rq.append(dict(r=rr,primes=A['primes'],remainders=V))
              counts[f'open-{k}']+=1
              print('STILL OPEN',rr,A['primes'],V,flush=True)
          else:
              print('closed by pair-anchor coverage',rr,A['primes'],flush=True)
  print(dict(counts),'open U',len({x['r'] for x in Rq}),flush=True)
  Path('pair-anchor-unhandled.json').write_text(json.dumps(Rq,separators=(',',':'))+'\n')
