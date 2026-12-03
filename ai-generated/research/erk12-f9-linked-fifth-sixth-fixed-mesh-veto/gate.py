"""Replay the third original reverse gate from the fixed scalar mesh only."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from math import prod
import os

here=Path(__file__).resolve().parent
primary=here.parent/"erk12-f9-linked-fifth-sixth-order10"/"build.py"
if not primary.exists():
    primary=Path(os.environ["RK_RESEARCH_DIR"])/primary.parent.name/primary.name
assert sha256(primary.read_bytes()).hexdigest()==(here/"mesh-build.sha256").read_text().strip()
spec=spec_from_file_location("fixed_linked_scalar_mesh",primary)
b=module_from_spec(spec)
spec.loader.exec_module(b)

F,O,Z=b.F,b.O,b.Z
x,t,w=b.raw[::-1],b.T[::-1],b.la[::-1]
assert t[0]==0 and all(t[i] for i in (1,2,3))
assert all(x.count(x[i])==1 and w[i].bounds()[0]>0 for i in (1,2,3))
n=[]
for a in t[1:]:
    if a not in n:
        n.append(a)
assert len(n)==8
assert all(b.ev(list(map(F,b.K)),c) for c in x[1:])
nn=lambda u:prod((u-v for v in n if u!=v),start=O)
kg=lambda i:b.ev(list(map(F,b.K)),x[i])*nn(t[i])

d=[Z,-w[1]*t[1]**2/2]
k=d[1]*kg(1)
d+=[k/kg(i) for i in (2,3)]
assert k and all(d[1:]) and w[1]*t[1] and t[2]!=t[1]
old=(w[2]*t[2]**2/2+d[2])/(w[1]*t[1])
g1=-w[1]*t[1]**3/3
g2=old*w[1]*t[1]**2-w[2]*t[2]**3/3
p=g1/d[1]+(g2/d[2]-g1/d[1])*(t[3]-t[1])/(t[2]-t[1])
q=(old*d[1]/d[2])*(t[3]-t[1])/(t[2]-t[1])
(z1,z2),piv=b.solve([[w[i]*t[i]**j for i in (1,2)]for j in (1,2)],
                    [w[3]*t[3]**2/2+d[3],w[3]*t[3]**3/3+p*d[3]])
assert piv==[0,1]
res=z1*d[1]+z2*d[2]-q*d[3]
assert res.within("808534/1000000000","808535/1000000000")
print("all eight actual off-contact labels and the first three live distinct reverse donors guarded")
print("third reverse singleton-original MDelta residual in (.000808534,.000808535)")
print("exact quadratic-field receipt from mesh and original weights only; no candidate B used")
