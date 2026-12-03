#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy
from flint import arb_mat

R=Path(__file__).resolve().parents[1]
def load(name,hash):
    D=R/("dirk14-diffuse-d2-direct-signed-degree-five-"+name)
    M=D/"SHA256SUMS"
    assert sha256(M.read_bytes()).hexdigest()==hash
    for line in M.read_text().splitlines():
        hh,f=line.split(maxsplit=1)
        assert sha256((D/f).read_bytes()).hexdigest()==hh
    with redirect_stdout(StringIO()) as cap:
        A=runpy.run_path(str(D/"replay.py"))
    assert cap.getvalue()==(D/"expected.txt").read_text()
    return A

H=load("ninth-h-only","ca099ae2263380abc9e3e4eebc74f0aa26d8c2b8f28b4d1860d4e547ceb3650c")
T=load("transverse-old-orientation","f4e02ff6426a20d31d04592d87b4027c6ac0de750919ab530a0ae753e005e6fc")
for key in ("I","Z","B","D","dot","pe","eq","nz","a","b","s2","tnew"):
    globals()[key]=H[key]
D.__init__.__globals__["n"]=7
norms=H["P"]["norms"]
circuit=H["P"]["residual_circuit8"]
Jall=T["Jall"]
def f(tau,d,y,e,x,a,b):
    c=circuit(s2,Z,I,a,b,Jall,norms)
    r,u=c(tnew,tau,d,y,e,x,extra=True)
    orient,cc,_,_=T["orientation"](a,b,Jall,I,Z)
    z=x/e
    factor=pe(u["F6"],z)*(z-tau)*(z-y)/pe(u["I"],x)
    return [*r[:5],orient],factor*r[5],r[5],cc[2]/cc[1],factor

point=[*H["box"],a,b]
w=[D(x,[I if i==j else Z for i in range(7)])for j,x in enumerate(point)]
rr,delta,divided,lc,fac=f(*w)
for p in rr:eq(p.x)
eq(lc.x);nz(fac.x)
js=arb_mat([[p.d[i]for i in (0,1,2,3,4,6)]for p in rr])
det=js.det()
assert B("2.0759e-16")<det<B("2.0760e-16")
dir0=list(js.inv()*arb_mat([[-p.d[5]]for p in rr]))
ds=[*dir0[:5],I,dir0[5]]
assert B("14.894")<ds[6]<B("14.895")
assert B("-103.725")<delta.x<B("-103.724")
assert B("-193692")<dot(ds,delta.d)<B("-193691")
assert B(".00086260")<dot(ds,divided.d)<B(".00086262")
assert B("1117")<dot(ds,lc.d)<B("1119")
print("Live exterior six-variable implicit square under the actual old orientation and literal h-only ninth.")
print("Physical scalar-six derivative in (-193692,-193691); moving paired degree-six coefficient derivative in (1117,1119).")
print("Strict scalar-six failure at the reference. Local continuation and tangent only; no common high root.")
