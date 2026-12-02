#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy

R=Path(__file__).resolve().parents[1]
D0=R/"dirk14-diffuse-d2-direct-signed-degree-five-exterior-eight"
M0=D0/"SHA256SUMS"
assert sha256(M0.read_bytes()).hexdigest()=="67dd2a68090dc0b88706914d7ab1095bb98fbbf9b5a7a889295d8cfba9b9c0e2"
for line in M0.read_text().splitlines():
    h0,f0=line.split(maxsplit=1)
    assert sha256((D0/f0).read_bytes()).hexdigest()==h0
with redirect_stdout(StringIO()) as cap:
    P=runpy.run_path(str(D0/"replay.py"))
assert cap.getvalue()==(D0/"expected.txt").read_text()
for n0 in ("B","I","Z","D","W","A","jacs","exact","pe","pd","pp","pm","hull","eq","nz"):
    globals()[n0]=P[n0]

def pair_polynomial(a,b,Js,one,zero):
    va=[pe(p,a)for p in Js[5:8]]
    vb=[pe(p,b)for p in Js[5:8]]
    c=[va[1]*vb[2]-va[2]*vb[1],va[2]*vb[0]-va[0]*vb[2],va[0]*vb[1]-va[1]*vb[0]]
    k=c[1]
    Q=[zero]
    for p,d in zip(Js[5:8],c):Q=pai(Q,pm(p,d/k))
    u,r=pd(Q,hull([a,b]))
    return c,[zero]+u,r

def orientation(a,b,J,one,zero):
    c,p,r=pair_polynomial(a,b,J,one,zero)
    p0=[zero]+[u*one/(j+1)for j,u in enumerate(p)]
    B3=hull([one,a,b])
    F=pp(B3,B3)
    V=[u*one/(m+1)for m,u in enumerate(pp(F,p0))]
    return sum(V),c,p,r

pai=A["pai"];Jall=[*jacs,list(map(exact,A["jack"](7)))]
for k,(ll,mul)in enumerate(W["ints"]):
    ss=W["B"](ll[0]).union(W["B"](ll[1]))
    d=W["P"](W["di"])(ss).sqrt()
    a0,b0=(ss-d)/2,(ss+d)/2
    Q,c,p,rr=orientation(a0,b0,Jall,I,Z)
    eq(Q);eq(c[2]);nz(c[1]);nz(c[0])
    for v in rr:eq(v)
    ans,cc,_,_=orientation(D(a0,[I,Z,Z,Z,Z,Z]),D(b0,[Z,I,Z,Z,Z,Z]),Jall,I,Z)
    o1,o2=ans.d[:2];d1,d2=cc[2].d[:2]
    eq(ans.x)
    j=o1*d2-o2*d1
    nz(o1);nz(o2);nz(j)
    if k==0:
        assert B("7.44e-11")<j<B("7.46e-11")
    else:
        assert B("-6.65e-12")<j<B("-6.62e-12")
print("Both exact real degree-five old pairs have strictly live orientation/degree-stratum Jacobians.")
print("The old projected orientation opens in a genuine real direction, with no division by the changing sixth coefficient.")
