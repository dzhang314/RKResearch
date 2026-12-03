from pathlib import Path
from os import environ
from hashlib import sha256
import sys
P=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",P.parent))
Q=R/"erk12-f15-rough-w-first-old-contact-nineteen-ten"
if not Q.exists():Q=P.parent/Q.name
m=(Q/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()=="758eadd3b28388c356112a16c911a965d93a38ba227b54a63eb4d51b645ad017"
for ln in m.decode().splitlines():
    h,n=ln.split()
    assert sha256((Q/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(Q))
import bound as bd
import tableau as tab
from contact import eq,det2,det3,card,val,I,mul,add,scale,nodal,prim,dot
from rooted import graft,multi,phi_stage,phi_vec,density,key
sys.path.pop(0)
