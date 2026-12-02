#!/usr/bin/env python3
"""Exact raw helper timing and rank fixture over the actual local ninth."""
from contextlib import redirect_stdout
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from io import StringIO
from pathlib import Path
from sympy import Poly,Rational as Q,expand,symbols

P=Path(__file__).resolve().parents[1]/"dirk14-two-pair-delayed-actual-ninth"
B=P/"SHA256SUMS"
assert sha256(B.read_bytes()).hexdigest()=="0737820da5d07fd9b9f639aa07bd5ff12e9e5b068feb162ab5fc106a2ea0589b"
for ln in B.read_text().splitlines():
    h,f=ln.split(maxsplit=1)
    assert sha256((P/f).read_bytes()).hexdigest()==h
S=spec_from_file_location("li9",P/"replay.py")
D=module_from_spec(S);S.loader.exec_module(D)

r,u=symbols("r u")
lam=3*(r-1)*(r-2)
assert expand(6*(1-r)*(1-u)-lam-3*(r-1)*(2*u-r))==0
print("With only four earlier separated donors, live raw helper would force the forbidden 2u=r.")

with redirect_stdout(StringIO()):
    h,t,sigma=D.shape()
    H=D.L.physical(1,2)
n,Z,I=H.n,H.Z,H.I
Y=H.YS+[I]
W=H.hs+[2*H.gamma*n(h)]
G0=H.g+[n(Q(-1,6))]
f=[[v**j for v in Y]for j in range(6)]+[G0]+[[v**j*w for v,w in zip(Y,W)]for j in range(3)]
want=H.tar(Y[-1],G0[-1],W[-1])
tau=H.alpha*n(t)
A9=H.lin([R[:-1]for R in f[:8]],[q-tau*R[-1]for q,R in zip(want[:8],f[:8])])+[tau]
A=[*H.A,A9]
for j,row in enumerate(A):
    assert [H.dot(row,R)for R in f]==H.tar(Y[j],G0[j],W[j])
eta=n(Q(1,2))
pos=[0,1,2,3,4,6,7,8,9]
insert=lambda row,value:row[:5]+[value]+row[5:]
YY=insert(Y,n(Q(3,5)))
assert all(YY[5]!=y for y in Y)
bb=insert([I]*9,Z)
G=insert(G0,Z)
HH=insert(W,Z)
X=[eta*y for y in YY]
rr=Y[2]
ell=3*(rr-I)*(rr-2)
a=H.lin([[v**j for v in Y[:5]]for j in range(4)]+[G0[:5]],
        [Z,Z,Z,ell,I])
raw=[[Z]*10 for _ in range(10)]
for i,row in enumerate(A):
    for j,v in enumerate(row):
        raw[pos[i]][pos[j]]=eta*v
for j,v in enumerate(a):
    raw[5][j]=eta*v
def act(M,v):
    return [H.dot(row,v)for row in M]
def audit(M):
    assert all(not M[i][j]for i in range(10)for j in range(i+1,10))
    TH=[a/eta-g/2 for a,g in zip(act(M,G),G)]
    assert TH==insert(W,I)
    def defect(j):
        return [d-b*x**(j+1)/(j+1)for d,b,x in zip(act(M,[b*x**j for b,x in zip(bb,X)]),bb,X)]
    assert all(not a for j in (0,1)for a in defect(j))
    assert defect(2)==[eta**3*g for g in G]
    assert defect(3)==[eta**4*(3*g/2+ell*b)for g,b in zip(G,TH)]
    return act(M,TH)
before=audit(raw)
raw[6][5]=I
after=audit(raw)
assert [a-b for a,b in zip(after,before)]==[Z]*6+[I]+[Z]*3
print("Exact raw five-donor helper, D0/D1/D2/D3 and all 90 active checks pass; a genuine later tap changes the augmented marked action alone.")
