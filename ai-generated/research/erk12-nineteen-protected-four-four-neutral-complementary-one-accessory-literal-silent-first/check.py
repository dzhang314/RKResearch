"""Nonvanishing on the fixed Lobatto nodes; no free raw clock is specialized."""
from itertools import permutations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    "erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete"))
from lobatto import K,roots,monic,J,ev,orbits
nodes=[K(0),*roots]; F=monic(nodes)
def column(a,j):
    p=monic(v for v in nodes if v!=a)
    return (J(p,j)-J(F,j)*J(p,a)/J(F,a))/ev(p,a)
def beta(j):
    p=monic(v for v in [*nodes,K(1)] if v!=j)
    return J(p,K(1))/ev(p,j)
for a,j in permutations(roots,2):assert column(a,j)
print("PASS all 20 directed first-score taps")
for ix in orbits():
    a,h,c,d,e=[roots[k] for k in ix]
    u,y,x=[1-j for j in (c,d,e)]
    od=beta(d)*y*y*(y/x-K(3)/2)
    oe=-beta(e)*x*x/2
    assert (y-u)*od*column(a,d)+(x-u)*oe*column(a,e)
    print("PASS",''.join(map(str,ix)),"exterior signed moment")
