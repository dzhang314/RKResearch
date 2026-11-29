"""Literal ancillary gates for the real Lobatto fixed-fusion endpoint reduction."""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-twenty-two-real-lobatto'))
from build22 import K,H,J,Z,O,fchart,merge,reverse,nodal,scale,intp,ev
F,D,_=fchart()
assert len(merge(F,[Z]*len(F))[0])==9
assert [sum(row,Z) for row in F]==list(map(K,['0','1/3','2/3','1/3','1','1/2','1','1','1/2']))
xs=[Z,(O-J/33)/2,(O-H/33)/2,K(1,2),(O+H/33)/2,(O+J/33)/2,O]
ys=[O-x for x in xs]
nm=(1,2,4,5)
assert all(any(xs[i].v[k] for k in range(1,8)) for i in nm)
G=nodal([Z,O,K(1,2)])
P=scale(nodal([Z,Z,O,O]),K(1,4))
assert intp(G)==P
n=0
for ar,r in product(range(6),nm):
    R,D=reverse(ys[ar],ys[r])
    assert [sum(row,Z) for row in R]==[Z,ys[ar],K(1,2),O,O,ys[r]]
    dc=[row[5] for row in D]
    assert dc[-1] and dc==scale(G,dc[-1])
    assert all(ev(intp(dc),ys[i]) for i in range(1,6))
    assert all(R[5][i] for i in range(1,5))
    assert R[4][0] and R[4][3] and R[3][1] and R[2][1]
    n+=1
print('nine distinct fixed forward rows; four nonrational interior candidates')
print('six positive reverse separation gates and first-interior primitive, all',n,'exact reverse choices')
