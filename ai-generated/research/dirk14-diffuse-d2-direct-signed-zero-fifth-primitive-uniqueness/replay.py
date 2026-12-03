#!/usr/bin/env python3
from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
import runpy
R=Path(__file__).resolve().parents[1]
D=R/"dirk14-diffuse-d2-direct-signed-double-echo-level"
M=D/"SHA256SUMS"
assert sha256(M.read_bytes()).hexdigest()=="844ddeea0e3db36ba21c319a2a2134f80aa3f3c2a1c74bfad5ede32b0b8b31c6"
for l in M.read_text().splitlines():
    h,f=l.split(maxsplit=1)
    assert sha256((D/f).read_bytes()).hexdigest()==h
with redirect_stdout(StringIO()) as cap:
    L=runpy.run_path(str(D/"replay.py"))
assert cap.getvalue()==(D/"expected.txt").read_text()
v=L["v"];K=v["K"];k=v["elt"];Y=v["Y"]
T=v["ys"][:6];G=v["gs"][:6];A=v["A"][:6]

P=v["P"];H=v["H"];S=v["S0"];fit=v["fit"];ev=v["ev"]
T=T[:5];G=G[:5];A=A[:5]
assert T[0]==K.zero and G[0]==K.zero and all(G[1:])
assert len(set(T))==5 and not A[4][4]
L4=v["hull"](T[:4]);L5=v["hull"](T)
r=fit(T[:4],G[:4]);a=k(r.nth(3))
r1=Y*r-L4.mul_ground(a)
assert r.degree()<=3 and r1.degree()<=3
assert all(ev(r1,t)==g*t for t,g in zip(T[:4],G[:4]))
u=H-P(r);b=S-P(r1);P4=P(L4)
assert u.degree()<=1 and b.degree()<=2 and P4.degree()<=2
C=k(u.nth(0));M=k(u.nth(1));Kap=K.one+M
cg=a*(K.one/k(4)-M)
assert cg and r.integrate()==u*r+L4.mul_ground(cg)
assert r1.integrate().mul_ground(Kap)==(Y-v["pol"](K.to_sympy(C)))*r.integrate()-L4.integrate().mul_ground(k(5)*a/k(4))
assert b.mul_ground(Kap)==(Y-v["pol"](K.to_sympy(C)))*u+P4.mul_ground(k(5)*a/k(4))
F=u*L4.integrate()+r.integrate()*P4
cc=k(F.LC())
assert cc and F==(Y*L5).mul_ground(cc)
count=0
for i,(g,t,z) in enumerate(zip(G,T,A)):
    assert len(z)==i+1
    for j in range(5):
        p=Y**j
        assert sum(w*x**j for w,x in zip(z,T[:i+1]))==t**(j+1)/k(j+1)+g*ev(P(p),t)
        count+=1
    for j,Q in enumerate((H,S)):
        assert sum(w*g0*t0**j for w,g0,t0 in zip(z,G[:i+1],T[:i+1]))==g*ev(Q,t)
        count+=1
assert count==35
print("First-four primitive and actual marked transfer are exact and the primitive coefficient is live.")
print("The zero-self scalar compatibility polynomial is exactly a nonzero constant times Y times the actual five-clock hull.")
print("All 35 literal first-five reads pass, with actual fifth self zero. The portable guarded zero-fifth obstruction is proved in the note.")
