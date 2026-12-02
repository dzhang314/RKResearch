#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from flint import arb_mat
import runpy

R=Path(__file__).resolve().parents[1]
def load(name,hash):
    D=R/("dirk14-diffuse-d2-direct-signed-degree-five-"+name)
    M=D/"SHA256SUMS"
    assert sha256(M.read_bytes()).hexdigest()==hash
    for line in M.read_text().splitlines():
        h0,f0=line.split(maxsplit=1)
        assert sha256((D/f0).read_bytes()).hexdigest()==h0
    with redirect_stdout(StringIO()) as cap:
        P=runpy.run_path(str(D/"replay.py"))
    assert cap.getvalue()==(D/"expected.txt").read_text()
    return P
E=load("polar-eights","cccf74cc51e404dbd5b406af4c23fa87f7337d4626417b470d8be1fa83bee705")
T=load("transverse-old-orientation","f4e02ff6426a20d31d04592d87b4027c6ac0de750919ab530a0ae753e005e6fc")
orientation,Jall=T["orientation"],T["Jall"]
for n0 in ("pol8_maker","lin_seven","t6","a","b","D","B","I","Z","jacs","norms","der",
           "hull","pe","leaves","cases","eq","nz"):
    globals()[n0]=E[n0]
def movpole(k,t,e,x,a,b):
    f=pol8_maker(lin_seven,t6,a,b,jacs,norms,I,Z,k)
    r,u=f(t,e,x,full=True)
    S0,cc,_,_=orientation(a,b,Jall,I,Z)
    dq=cc[2]/norms[5]
    F=der(hull(u["ys"]))
    rr0=sum(y*u["lam"](y)*pe(jacs[5],e*y)/(g*pe(F,y))for y,g in zip(u["ys"],u["gg"]))
    return r[0]+dq*rr0,r[1],r[2],S0
for i,u in enumerate(leaves):
    k=cases[i][0]
    z=[*u["box"],a,b]
    w=[D(v,[I if j==i else Z for j in range(6)])for i,v in enumerate(z)]
    rr=movpole(k,*w)
    for p in rr:eq(p.x)
    ab=-rr[3].d[3]/nz(rr[3].d[4])
    M=arb_mat([p.d[:3]for p in rr[:3]])
    pivot=nz(M.det())
    col=M.inv()*arb_mat([[-p.d[3]-ab*p.d[4]]for p in rr[:3]])
    for v in col:nz(v)
    assert B("1.475")<ab<B("1.476")
    bounds=(
      (("-6.51e-26","-6.50e-26"),("-29.14","-29.13"),("6.25","6.26"),("-.01624","-.01623")),
      (("1.08e-26","1.10e-26"),("-242.23","-242.22"),("5.41","5.42"),("6.23","6.24"))
    )[i]
    for v,(l,h) in zip((pivot,*col),bounds):assert B(l)<v<B(h)
print("The full old-pair scalar equation and true eighth read have a nonsingular actual implicit square at both polar fixtures.")
print("Moving the actual oriented old pair changes tau, physical scale and eighth clock on each real local branch.")
print("Only local signed scalar-plus-eight continuation across the degree-five stratum. No ninth or ordinary-order claim.")
