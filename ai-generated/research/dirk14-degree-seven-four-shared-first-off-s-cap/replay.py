#!/usr/bin/env python3
"""The next true weighted read excludes this fixed positive joint prefix."""
import contextlib
from hashlib import sha256
import io
from pathlib import Path
from runpy import run_path

P=Path(__file__).resolve().parent.parent/"dirk14-degree-seven-four-shared-joint-first-off"
assert sha256((P/"SHA256SUMS").read_bytes()).hexdigest()==(
    "f10994f9344115f30af7771bdf7b3baf6eb6d9ac2ba479df392f1828f5efd66e")
assert sha256((P/"replay.py").read_bytes()).hexdigest()==(
    "a555f378cae80acce82e875cd286eb29acb3e45a4064db04713b8b2a037993cf")
assert sha256((P/"deflation.py").read_bytes()).hexdigest()==(
    "23e1f72e41ad50121fe142a0b71b60e0262fca0a1441ece6cf077d54ecd1acfd")
with contextlib.redirect_stdout(io.StringIO()):
    v=run_path(str(P/"replay.py"))
names=("ref","decode","d0","Cc","ev","Xn","rs","rr","wn","htrue","dot","pack","hh","nz","bb","Z")
globals().update({k:v[k]for k in names})
null=[1/nz(w*ev(hh(Xn[:i]+Xn[i+1:]),x))for i,(w,x) in enumerate(zip(wn,Xn))]
assert any(0 not in dot([w*h*x**j for w,h,x in zip(wn,htrue,Xn)],null)for j in range(3))
U0=ref(decode(d0)[:8])
U1=ref(decode([x*y for x,y in zip(Cc,d0)])[:8])
Y0=[ev(U0,x)for x in Xn[5:]]
Y1=[ev(U1,x)for x in Xn[5:]]
T=[Y0[(i+1)%3]*Y1[(i+2)%3]-Y0[(i+2)%3]*Y1[(i+1)%3]for i in range(3)]
assert all(0 not in x for x in T)
rplus=rs+[rr]
early=[w*dot(R0,[x*x*y for x,y in zip(Xn,htrue)])for w,R0 in zip(wn,rplus)]
assert 0 not in early[5]
Ss=early[:5]+[early[5]*x/nz(T[0])for x in T]
assert all(0 in dot(Ss[5:],v0)for v0 in (Y0,Y1))
for G,(lo,hi) in zip(pack,[("8.33730e-8","8.33731e-8"),("-3.05134e-8","-3.05133e-8")]):
    assert bb(lo)<dot(Ss,G)<bb(hi)
print("The fixed physical S projection is unique and both original printed reads fail strictly.")
