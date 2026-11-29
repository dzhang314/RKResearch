"""Exact first-pilot census for the only nonzero repeated late clock."""
from collections import Counter
from itertools import permutations,product
import sys
from pathlib import Path
sys.path.insert(0,sys.argv[1] if len(sys.argv)>1 else str(Path(__file__).resolve().parent.parent / "erk12-twenty-two-real-lobatto"))
from build22 import K,Z,O,H,J,nodal,mul,plus,minus,scale,ev,intp
m=K(1,2)
allclk=[Z,(O-J/33)/2,(O-H/33)/2,m,(O+H/33)/2,(O+J/33)/2,O]
elig=tuple(allclk[i] for i in (1,2,4,5))
assert [(a,c)for a,c in permutations(allclk[1:],2)if 2*a==c]==[(m,O)]
assert not [(a,c)for a,c in permutations(allclk[1:],2)if 3*a==2*c]
for r,y in product(elig,repeat=2):
    assert ev(intp(nodal([Z,m,O,r])),y)
print('early zero-clock repeat: 16 quartic integrals nonzero',flush=True)
def interp(nodes,vals):
    ps=[Z]
    for i,x in enumerate(nodes):
        g=nodal([u for j,u in enumerate(nodes)if i!=j])
        ps=plus(ps,scale(g,vals[i]/ev(g,x)))
    return ps
stat=Counter()
surv=[]
for ii in permutations(range(1,7),4):
    a,b,c,r=(allclk[i]for i in ii)
    stat['total']+=1
    if not (2*a-c)*(2*b-c):
        stat['bad repeated-clock slope']+=1
        continue
    d0=6*a*b-4*a*c-4*b*c+3*c*c
    if not d0:
        stat['singular third donor']+=1
        continue
    L=lambda y: -a*b*c+(2*a*b-a*c-b*c+c*c)*y
    if not L(r):
        stat['inconsistent sixth donor']+=1
        continue
    nodes=[Z,a,b,c,r]
    W=nodal([Z,Z,c,c])
    assert all(L(y)for y in nodes)
    J0=interp(nodes,[ev(W,y)/L(y)for y in nodes])
    if not J0[-1]:
        stat['singular cubic decoder']+=1
        continue
    K0=minus(mul(J0,[c,O]),scale(nodal(nodes),J0[-1]))
    assert len(K0)==6 and not K0[-1]
    assert ev(J0,c)==Z and ev(K0,c)==Z
    assert ev(J0,Z)==Z and ev(K0,Z)==Z
    for jj,y in enumerate(elig):
        stat['first sites']+=1
        j,k=ev(J0,m),ev(K0,m)
        u,v=ev(intp(J0),y),ev(intp(K0),y)
        if u*k==v*j:
            stat['zero determinant']+=1
            if j==k==Z and (u or v):continue
            surv.append((ii,jj,J0,K0))
print('exact first-pilot census:',dict(stat),flush=True)
print('admissible first-pilot pairs:',[(p,i)for p,i,_,_ in surv],flush=True)
assert not surv
assert stat==Counter({"total":360,"first sites":1328,"zero determinant":240,"bad repeated-clock slope":24,"inconsistent sixth donor":4})
