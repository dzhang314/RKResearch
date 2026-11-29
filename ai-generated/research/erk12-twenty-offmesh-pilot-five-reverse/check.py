"""Exact first-two repaired primitive ranks for an off-mesh forward pilot."""
from itertools import permutations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-twenty-two-real-lobatto'))
from build22 import K,H,J,Z,O,ev,intp,nodal,fchart,phi,span,dt,pad,trees,fac
mid=K(1,2)
xs=[Z,(O-J/33)/2,(O-H/33)/2,mid,(O+H/33)/2,(O+J/33)/2,O]
ys=[O-x for x in xs]
nm=(1,2,4,5)
F,D,_=fchart()
clock=[sum(row,Z)for row in F]
assert len(F)==9
assert not dt(F[1],clock)==clock[1]**2/2
assert all(dt(F[i],[t*t for t in clock])!=clock[i]**3/3 for i in (2,3))
assert all(xs[i] not in clock for i in nm)
# Physical old endpoint/midpoint incoming forms on all raw data.
def row(D,I):
    return [sum((d[j]*I**(n+1)/K(n+1)for n,d in enumerate(D)),Z)for j in range(9)]
assert pad(F[7],9)==row(D,O)
assert pad(F[8],9)==row(D,mid)
Q=lambda r:nodal([Z,O,r])
assert all(ev(intp(Q(ys[j])),ys[i])for i in nm for j in range(1,6))
assert all(ev(intp(Q(ys[j])),mid)for j in nm)
census=0
for ri in nm:
    r=ys[ri]; q=Q(r); kr=r*r*(3-2*r)
    leak=-ev(intp(q),mid)
    kap=[4*(r**k-kr)/(r*r*(1-r)**2)for k in range(1,5)]
    om=[mid**k+leak*h for k,h in enumerate(kap,1)]
    for ai,bi in permutations(nm,2):
        a,b=ys[ai],ys[bi]
        rows=[[a**(k+1)/K(k+1)for k in range(1,5)],
              [b**(k+1)/K(k+1)for k in range(1,5)],
              [a**k for k in range(1,5)],om]
        assert len(span(rows))==4
        census+=1
assert census==48
print('20 earliest cubic integrals, four midpoint leaks, old literal incoming rows, and all 48 repaired first-pair ranks exact')
