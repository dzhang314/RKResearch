"""Check ordering and both division-free identities on all complete reduced fibres."""
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import os,sys
sys.dont_write_bytecode=True
R=Path(os.environ.get("RK_RESEARCH_DIR",Path(__file__).resolve().parent.parent))
p=R/"scalar-fibre-complete-reduction"/"independent.py"
assert sha256(p.read_bytes()).hexdigest()=="49c3231088c64a01313c336fb9a3dceb7d704fc2e262130e95e488ab9f72a4c0"
spec=spec_from_file_location("complete",p);Q=module_from_spec(spec);spec.loader.exec_module(Q)
def col(t,m):return t[0][0]*m[0][1]-t[0][1]*m[0][0]
def row(t,m):return t[0][0]*m[1][0]-t[1][0]*m[0][0]
for p in (1009,1013,1033):
    for u in (1,2):
        r=Q.phase(u,p);g=Q.S((0,1));v,a,y,x=(Q.S(r["values"][s])for s in ("v","a","c4","c5"))
        m,k,t=Q.literal_pencil(g,u,v,a)
        assert col(t,m)*row(t,m)==-t[0][0]**2*Q.determinant2(m)
        assert row(t,k)==(1-x)*row(t,m) and col(t,k)==(1-y)*col(t,m)
        inv=Q.S(r["units"]["first strictly transferred head pair"]["inv"])
        assert col(t,m)*inv==Q.S(r["units"]["first middle clock divisor"]["p"])
        assert row(t,m)*inv==Q.S(r["units"]["second middle clock divisor"]["p"])
        print("phase",u,"prime",p,"degree",r["degree"],": both ordered clocks, both literal divisors, and product identity agree")
