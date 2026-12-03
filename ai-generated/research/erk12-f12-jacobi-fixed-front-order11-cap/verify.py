from pathlib import Path
from hashlib import sha256
from os import environ
import sys
R=Path(environ.get("RK_RESEARCH_DIR","/tmp/rk-moving/ai-generated/research"))
P=R/"erk12-f12-seven-raw-jacobi-nineteen-nine"
if not P.is_dir():P=Path(__file__).resolve().parent.parent/P.name
m=(P/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()=="2584d0931fe884e58597c015fe76213a0a2cbd9be12fc400ad1aa9756ebe0dad"
for line in m.decode().splitlines():
    d,n=line.split();assert sha256((P/n).read_bytes()).hexdigest()==d
sys.path.insert(0,str(P))
from build import A,O,Z,zr,nz,geom,build,mul,I,dot
import bound_open
from rooted import graft,multi,phi_stage,phi_vec,density,size,key
sys.path.pop(0)
from math import prod

S=geom();E=S["E"];H=S["L"][2];q=S["Q"][2]
hh=[I([Z]*j+mul(E,H))for j in range(3)]
delta=nz(hh[0]*hh[2]-hh[1]**2)
assert abs(nz(hh[0])).lower()>A(".007")
assert abs(delta).lower()>A("5e-7")
print("continuous original high actuator moments",*[p.str(20)for p in hh])
print("exact fixed-front affine multiplier high determinant",delta.str(22))
for label,gen,rec in (("graft",graft,phi_stage),("multisets",multi,phi_vec)):
    ev=rec(S["A"]);bp={}
    for t in gen(7)[7]:
        if all(size(v)<=5 for v in t):
            bp[key(t)]=dot(q,ev(t))*prod(density(v)for v in t)
    a="[[][][][][][]]";b="[[[][][][]][]]"
    r=nz(bp[b]-bp[a]);assert r>A(".011")
    print(label,"two normalized actual safe high profiles",a,b,r.str(22))
