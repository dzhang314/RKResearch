from os import environ
from pathlib import Path
from hashlib import sha256
import sys
P=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",P.parent))
C=R/"erk12-f15-rough-w-four-cardinal-chain8-sensitivity"
if not C.exists():C=P.parent/C.name
m=(C/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()=="df135576f05cc455ca84c913dcdab24ea3811b138d8d01727d0f455dc7bda159"
for ln in m.decode().splitlines():
    h,n=ln.split()
    assert sha256((C/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(C))
from chain_bound import read as chain_read,bd
from no_tap import simple
from sensitive import early_p8
sys.path.pop(0)
from rough import val,I,mul,nodal,card,prim,add,scale,c2root,eq
