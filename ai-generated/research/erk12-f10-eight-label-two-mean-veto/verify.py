"""Replay dependencies and check degree-safe cardinal and literal relative-word gates."""
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
from pathlib import Path
import os
import subprocess
import sys
import sympy as S

here=Path(__file__).resolve().parent
repo=Path(os.environ.get("RK_RESEARCH_DIR",str(here.parent)))
old=repo/"erk12-four-contact-eight-slot-high-label-veto"
pins={
    "README.md":"079edf74de24b7cad40b3be8499f311aa60fbad0f3094f1894b3d7784fb73855",
    "early.py":"8e22af70aa265f2e2f6208a9c7f277b87f93349a3e8223fd7f6b03eb6f7503b6",
    "early.log":"02a91fc9125ddd51c155c78413ec2ce67ba13f227e63dfae0f08c4fdc0b7b2cc",
}
for n,h in pins.items():
    assert sha256((old/n).read_bytes()).hexdigest()==h
assert subprocess.check_output([sys.executable,"-B",str(old/"early.py")])==(old/"early.log").read_bytes()
print("Pinned actual smooth-first two/three/four receiver table: exact cold replay")

def norm(w):
    v=Q(1)
    for d,b in enumerate(reversed(w),1):
        assert b in "CM"
        if b=="M": v/=d
    return v,len(w)
def check(d,pairs):
    assert all(len(w)==d for _,w in pairs)
    assert sum((Q(a)*norm(w)[0]for a,w in pairs),Q(0))==0
# D, Delta, g, h and the grades of all genuine centered inputs.
check(1,[(1,"M"),(-1,"C")])
check(2,[(1,"MC"),(-Q(1,2),"CC")])
check(2,[(1,"MM"),(-1,"MC")])
for j in range(3):
    check(j+3,[(1,"M"+"C"*j+"MC"),(-Q(1,2),"M"+"C"*(j+2))])
for j in range(2):
    for P in [[(1,"MCC"),(-Q(1,3),"CCC")],
              [(1,"MMC"),(-Q(1,2),"MCC")]]:
        check(j+4,[(a,"M"+"C"*j+w)for a,w in P])
check(3,[(1,"MCC"),(-Q(1,3),"CCC")])
check(3,[(1,"MMC"),(-Q(1,2),"MCC")])
print("Literal first and second primitive defect expansions; all marked true degrees 1 through 5")

x,y,z,a,b,c=S.symbols("x y z a b c")
V=S.Matrix([[1,1,1],[x,y,z],[x*x,y*y,z*z]])
assert S.factor(V.det()-(y-x)*(z-x)*(z-y))==0
assert S.factor(S.Matrix([[1,-1,0],[a,b,c],[x*a,x*b,y*c]]).det()
                -(a+b)*c*(y-x))==0
# A, B are opposite on D. Original h at a mate with vanished primary
# first removes its A tap; the two literal marked primary reads then
# pierce one or two intervening donors of distinct clocks.
assert S.factor(S.Matrix([[z,0,0],[a,b,c],[x*a,y*b,z*c]]).det()
                -z*b*c*(z-y))==0
d,mA,mB,A,B=S.symbols("d mA mB A B")
assert S.factor((A*mA+B*mB).subs(mB,-mA)-(A-B)*mA)==0
# Check the degree-cutoff cardinal kernel independently at signed,
# exterior rational nodes, including both on- and off-node affine roots.
nodes=list(map(Q,[-4,-1,0,2,3,4,8,13]))
den=[prod((t-u for u in nodes if t!=u),start=Q(1))for t in nodes]
for j in range(8):
    assert sum(t**j/d for t,d in zip(nodes,den,strict=True))==int(j==7)
for j in (3,4):
    assert S.Matrix([[(t**q)/d for t,d in zip(nodes,den,strict=True)]
                     for q in range(j+1)]).rank()==j+1
for v in (Q(0),Q(1,2)):
    C=S.Matrix([[(t-v)*t**q/d for t,d in zip(nodes,den,strict=True)]
                for q in range(4)])
    assert C.rank()==4
    for u in C.nullspace():
        w=S.Poly(S.interpolate([(t,(t-v)*q)for t,q in zip(nodes,u,strict=True)],x),x)
        assert w.degree()<=3
        if v in nodes:
            assert w.eval(v)==0 and w.exquo(S.Poly(x-v,x)).degree()<=2
print("Exact three-read duplicate rank, one/two-donor sensor rank, opposite-pair and cardinal/atom checks")
sys.stdout.write(subprocess.check_output([sys.executable,"-B",str(here/"hidden_early.py")]).decode())
