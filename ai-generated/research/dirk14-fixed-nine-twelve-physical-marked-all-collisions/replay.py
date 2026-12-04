"""All short scalar rules in the twelve-physical-row case."""
from pathlib import Path
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations
import os,hashlib
def packet(name,h):
 d=Path(__file__).resolve().parent.parent/name
 if not d.exists():d=Path(os.environ['RK_RESEARCH_DIR'])/name
 raw=(d/'SHA256SUMS').read_bytes()
 assert hashlib.sha256(raw).hexdigest()==h
 for line in raw.decode().splitlines():
  a,b=line.split();assert hashlib.sha256((d/b).read_bytes()).hexdigest()==a
 return d
packet('dirk14-fixed-nine-all-eleven-distinct-physical-marked','53e54b091dc5693748d3ffbb46c979d048f2794235889945fc04daa1aa4b8204')
base=packet('dirk14-eleven-active-rough-weight-physical-order-eleven','80d581c8d97b1b9a206331f5514ca1d437134b5f5144fd6e65f2650dda5defed')
sp=spec_from_file_location('source9',base/'geometry.py');g=module_from_spec(sp);sp.loader.exec_module(g)
# These are physical row numbers minus one.
nodes=[g.c0[k]for k in (0,5,1,2,6,7,8)]
old_f=[3,1,4,5,6]  # indices in nodes corresponding to physical 3,5,7,8,9
for i,t in enumerate(nodes):
 for z in nodes[:i]:g.nz(t-z)
g.nz(g.f0[1]-g.f0[3]);g.nz(g.h[1]-g.h[3])
checks=set();special=0
for d in range(1,5):
 for a in (0,1,2):
  for r in range(6):
   if r+int(a>0)>d or r+a<1:continue
   for old in combinations(old_f,r):
    K={0,1,*old};active=set(old)
    if a:K.add(2);active.add(2)
    free=d-1+a-int(a>0)
    if len(K)+2*free<=13:checks.add((tuple(sorted(K)),free))
    else:
     assert d==4 and a==2 and r==3 and 1 not in old and len(K)==6 and free==4
     for z in active:checks.add((tuple(sorted(K-{z})),free))
     special+=1
for K,k in sorted(checks):
 Q=g.hull([nodes[i]for i in K]);mu=[g.I(Q*g.X**j)for j in range(2*k+1)]
 val=g.M([mu[i:i+k+1]for i in range(k+1)]).det()
 assert abs(val)>g.A('3.70e-29')
assert len(checks)==94 and special==4
print('The two old repeated-coordinate f-values are distinct, as are their h-values.')
print('All four exceptional anchored distributions require one scalar-ineffective group. Across all cases there are 94 distinct finite Hankel tests; every determinant has absolute value greater than 3.70e-29.')
print('Together with the distinct-site interpolation, double variance, and the five- and six-label marked moment arguments, this excludes exactly twelve individually nonzero b_i f_i with arbitrarily repeated clocks after the fixed nine rows.')
