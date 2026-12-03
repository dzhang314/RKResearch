#!/usr/bin/env python3
from hashlib import sha256
from pathlib import Path
from sys import argv

root = Path(argv[1]) if len(argv) > 1 else Path(__file__).resolve().parents[1]
def source(name, digest):
    dep = root / ("dirk14-three-copy-" + name)
    m = (dep / "SHA256SUMS").read_bytes()
    assert sha256(m).hexdigest() == digest
    for line in m.decode().splitlines():
        h,n=line.split()
        assert sha256((dep/n).read_bytes()).hexdigest()==h
    p=dep/"replay.py"
    return p.read_text(), str(p)

gv_raw, gv_file=source("diffuse-generic-regular-sixth-cap",
                       "6f853dde3338bb10305ef870b68ed036dd3a1e8451c3728aba995e7dccd5d9a2")
recv_raw, recv_file=source("diffuse-regular-erased-fourth-cap","a270d94162b72d7ca15d6cf4509cbe82c561a4840f3267942c963e5867c452e1")
head, tail=gv_raw.split("xx=xs+[v]",1)
exec(compile(head, gv_file, "exec"))

def lcm_den(e):
    return e.a.d*e.b.d/e.a.d.gcd(e.b.d)
def by_degree(p,d):
    f,=[j for j,e in p.factor()[1] if j.total_degree()==d]
    return f/f.leading_coefficient()
def den_divides(e,p):
    for a0 in (e.a,e.b):
        q,rem=divmod(p,a0.d)
        assert q and not rem

V7=by_degree(lcm_den(v),7)
R9=by_degree(lcm_den(gv),9)
q=pu*(pu-1)*(pr-pu)
D10=(pr**3*(pr-2)*(pu-1)+(12*pr*pt-6*pt)*(pu-pr))
den_divides(v,q*V7)
den_divides(gv,q*V7**3*R9)
pv=val(p,v); fv=val(F4,v)
aJ=val(J(F4),v)/fv; aT=val(B2,v)/fv
b0=val(J(p),v)-aJ*pv
b1=val(SC(p),v)-val(m0,v)+aJ-aT*pv
b2=aT
D=b1+2*b2*gv
delta_hat=g*D/v
den_divides(delta_hat,q*pr*pt*(pr-1)**2*D10)
assert D==v*delta_hat/g
assert D*D==b1*b1-4*b2*b0
assert gv==(D-b1)/(2*b2)
tau=-(D+b1)/(2*b0)
assert tau*gv==1
R=D/val(S0,v)
den_divides(R,q*R9*(pr**2-6*pt)*(pr**3-6*pt)**2)
assert D==val(S0,v)*R
print("The signed discriminant root is finite on the original guards; both projective height charts are exact.")
print("On the stated open coefficient chart an original double pole forces the zero discriminant.")
exec(compile("xx=xs+[v]"+tail, gv_file, "exec"))
recv_tail=recv_raw.split("Pv=val(p,v)",1)[1]
exec(compile("Pv=val(p,v)"+recv_tail, recv_file, "exec"))
