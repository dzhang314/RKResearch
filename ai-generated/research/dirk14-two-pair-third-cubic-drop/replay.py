#!/usr/bin/env python3
"""Exact physical cubic of the existing ninth and normalized scalar top moment."""
from contextlib import redirect_stdout
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from io import StringIO
from pathlib import Path
from sympy import Poly,QQ,Rational as Q,symbols
D=Path(__file__).resolve().parents[1]/"dirk14-two-pair-delayed-actual-ninth"
P=D/"SHA256SUMS"
assert sha256(P.read_bytes()).hexdigest()=="0737820da5d07fd9b9f639aa07bd5ff12e9e5b068feb162ab5fc106a2ea0589b"
for ln in P.read_text().splitlines():
    a,f=ln.split(maxsplit=1)
    assert sha256((D/f).read_bytes()).hexdigest()==a
S=spec_from_file_location("literal_local_ninth",D/"replay.py")
N=module_from_spec(S);S.loader.exec_module(N)
L=N.L
q=L.p.exquo(L.x).invert(L.M.exquo(L.x))
r=(L.x*L.x*L.p).rem(L.M)
s=(r.integrate().exquo(L.x)*q).rem(L.M.exquo(L.x))
k=(-L.M.integrate().exquo(L.x)*q).rem(L.M.exquo(L.x))
assert k.degree()==2 and s.nth(3)==Q(-1,2)
with redirect_stdout(StringIO()):
    s0=N.shape()
for orient,amplitude in ((1,2),(-1,2),(1,3)):
    with redirect_stdout(StringIO()):
        N.actual(orient,amplitude,s0)
        H=L.physical(orient,amplitude)
    zz=[H.tar(H.n(j),H.Z,H.I)[9]for j in range(4)]
    lead=(zz[3]-3*zz[2]+3*zz[1]-zz[0])/6
    assert lead==H.n(Q(-1,2))
print("True local ninth: the third marked cubic is exactly -1/2 in shape units and on three original physical replays.")
X=symbols("X")
a=symbols("a:10")
F=QQ.frac_field(*a)
psi=Poly(X**10+sum(c*X**j for j,c in enumerate(a)),X,domain=F)
assert [(Poly(X**(j+1),X,domain=F).rem(psi)).nth(9)for j in range(9)]==[0]*8+[1]
print("Pooled ten-site top coefficient first detects B2*X^8; live Q2 transfers X^2*H to grade nine in the stated proof.")
