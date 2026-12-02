"""Primitive exact Bezout identities for the four residual factor classes."""
import json, itertools, math
from pathlib import Path
from flint import fmpq_poly as Q
import sys
old=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent/'sdirk-eight-ten-stage-depth-seven-finite-real-diagonals'
a=json.loads((old/'candidates.json').read_text())['factors']
groups=[(39,42),(81,),(24,33),(5,7,17,28)]
polys=[math.prod((Q(a['d'+str(n)]) for n in g),start=Q([1])) for g in groups]
def coeffs(p,d):
 return [int(x*d) for x in p]
def records():
 for (i,p),(j,q) in itertools.combinations(enumerate(polys),2):
  u,h,k=p.xgcd(q);assert u==Q([1])
  d=math.lcm(int(h.denom()),int(k.denom()))
  h,k=coeffs(h,d),coeffs(k,d)
  assert Q(h)*p+Q(k)*q==d
  bound=sum(map(abs,h))*sum(map(abs,coeffs(p,1)))+sum(map(abs,k))*sum(map(abs,coeffs(q,1)))+d
  yield i,j,d,h,k,bound.bit_length()
if __name__=='__main__':
 for i,j,d,h,k,b in records():
  print(groups[i],groups[j],'unit bits',d.bit_length(),'Bezout degrees',len(h)-1,len(k)-1,'sufficient radix bits',b,flush=True)
