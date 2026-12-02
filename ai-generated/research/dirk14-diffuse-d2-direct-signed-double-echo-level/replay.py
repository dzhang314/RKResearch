#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy
from flint import ctx

D=Path(__file__).resolve().parents[1]/"dirk14-diffuse-d2-degree-eight-resonant-scalar-seven"
M=D/"SHA256SUMS"
assert sha256(M.read_bytes()).hexdigest()=="685aaeade366a6f898a5c5f57e365aa664e5852d318eb856a557e00ed8a28cc5"
for l in M.read_text().splitlines():
    d,f=l.split(maxsplit=1)
    assert sha256((D/f).read_bytes()).hexdigest()==d
with redirect_stdout(StringIO()) as capture:
    W=runpy.run_path(str(D/"replay.py"))
assert capture.getvalue()==(D/"expected.txt").read_text()
ctx.dps=355
v=W["v"]
B,I,Z,X,nz,hull,root,sn,ap,wb,dot,wm,mom=[W[k]for k in (
    "B","I","Z","Y","nz","hull","root","sn","ap","wb","dot","wm","mom")]
t,r,e,Ue,F6,P,Q2=[v[k]for k in ("Y","r","e","Ue","F6","P","Q2")]
k=v["elt"];J=e.integrate()
z6,g0=v["ys"][:6],v["gs"][:6]
r2=v["fit"](z6,[g*z*z for g,z in zip(g0,z6)])
C,R=(J*(Q2-P(r2))-Ue*r2.integrate()).div(F6*t)
assert R.is_zero
qeff=k(Q2.nth(4))-k(r2.nth(5))*k(v["ps"][5].nth(4))
Dz=J.exquo(t*t).mul_ground(qeff)-t*C
assert C.degree()==Dz.degree()==2 and C.gcd(Dz).degree()==0
assert v["l"].nth(1)==-1
rh0=v["rho"];ca=v["c"];a5=v["a5"]
assert Ue==(t-v["pol"](v["K"].to_sympy(rh0)))*v["l"]+v["pol"](v["K"].to_sympy(ca))
assert J==v["l"]*e+r.mul_ground(ca)
r1=(t*r).rem(F6)
assert r1==e+r.mul_ground(rh0)
r0=r
assert g0[0]==v["K"].zero and all(g0[1:])
assert v["H"].degree()<=1 and v["S0"].degree()<=2 and Q2.degree()<=4
assert all(q.degree()<=3 for q in v["ps"][:5]) and v["ps"][5].degree()<=4
assert r1==e+r0.mul_ground(rh0)
assert r2==t*e+e.mul_ground(rh0)+r0.mul_ground(rh0*rh0)
ell=v["l"]
kap=k(1)+k(ell.nth(1))
assert ca and a5 and ca-kap*rh0**2
rhs=J*(t.mul_ground(ca)+v["pol"](v["K"].to_sympy(ca*rh0))-ell.mul_ground(rh0**2))
rhs+=J.integrate().mul_ground(kap*rh0**2-ca)
assert r2.integrate().mul_ground(ca)==rhs
q=J.exquo(t*t)
assert q.degree()==3 and q.nth(0)!=0 and q.gcd(q.diff()).degree()==0
assert J.gcd(Ue).degree()==0
assert t*r0-r1==F6.mul_ground(a5)
assert a5 and qeff
print("Exact degree-two level, coprime coefficients, original quadratic primitive decomposition and live reduced primitive-root guards.")
print("The scoped generic no-third or singular-ninth result is the written undivided argument, not a stage bound.")
