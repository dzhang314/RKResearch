"""Only finite Lobatto clock ratio and exact quartic primitive checks."""
from itertools import permutations,product
from pathlib import Path
import sys
sys.path.insert(0,sys.argv[1] if len(sys.argv)>1 else str(Path(__file__).resolve().parent.parent / "erk12-twenty-two-real-lobatto"))
from build22 import K,Z,O,H,J,nodal,ev,intp
m=K(1,2)
clocks=[(O-J/33)/2,(O-H/33)/2,m,(O+H/33)/2,(O+J/33)/2,O]
elig=[clocks[i]for i in (0,1,3,4)]
assert [(a,b)for a,b in permutations(clocks,2)if 2*a==b]==[(m,O)]
assert not [(a,b)for a,b in permutations(clocks,2)if 3*a==2*b]
for r,y in product(elig,repeat=2):
    f=nodal([Z,m,O,r])
    assert not ev(f,m) and ev(intp(f),y)
print('unique doubled Lobatto pair; no ratio 3/2; all 16 exact primitives are nonzero')
