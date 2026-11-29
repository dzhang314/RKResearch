"""Exact few-site gates for the transmitted-origin F10/R5 Lobatto splice."""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-twenty-two-real-lobatto'))
from build22 import K,H,J,Z,O,ev,intp,nodal,fchart
xs=[Z,(O-J/33)/2,(O-H/33)/2,K(1,2),(O+H/33)/2,(O+J/33)/2,O]
ys=[O-x for x in xs]
eligible=(1,2,4,5)
F,_,_=fchart()
c=[sum(row,Z)for row in F]
assert c==list(map(K,('0','1/3','2/3','1/3','1','1/2','1','1','1/2')))
assert all(xs[i] not in c for i in eligible)
def det(p,q,w):
    return sum((p[i]*(q[j]*w[k]-q[k]*w[j]) for i,j,k in [(0,1,2),(1,2,0),(2,0,1)]),Z)
singles=pair=0
for a,j in product(eligible,range(1,6)):
    r=ys[j]
    q=nodal([Z,O,r])
    f=[q,[Z]+q,[Z,2*r,O-2*r]]
    row=lambda y:[ev(p,y)for p in f]
    assert row(O)==[Z,Z,O] and row(Z)==[Z,Z,Z]
    for b in set(eligible)-{a}:
        v=[ev(intp(p),ys[b])for p in f]
        for s in (a,3):
            assert v[1]!=ys[s]*v[0]
            singles+=1
        assert det(v,row(ys[a]),row(ys[3]))
        pair+=1
assert singles==120 and pair==60
print('all 120 single clock-sensor tests and 60 two-pilot full tests nonzero; genuine earlier clock comparisons passed')
