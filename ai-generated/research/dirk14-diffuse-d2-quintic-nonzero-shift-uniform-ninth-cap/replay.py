#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy
from flint import ctx
R=Path(__file__).resolve().parents[1]
P=R/"dirk14-diffuse-d2-quintic-nonzero-shift-ninth-gate"
m=P/"SHA256SUMS"
assert sha256(m.read_bytes()).hexdigest()=="551fa06f613ceeaf6416054169981c7c220827838393406514d79836c277641f"
for l in m.read_text().splitlines():
    h,n=l.split(maxsplit=1)
    assert sha256((P/n).read_bytes()).hexdigest()==h
with redirect_stdout(StringIO()) as out:
    U=runpy.run_path(str(P/"replay.py"))
assert out.getvalue()==(P/"expected.txt").read_text()
ctx.dps=210
S=U["U"]
a,b,c,th,eta=(S[k]for k in ("xa","xb","ff","theta","eta"))
bb=U["b"];t,la=U["t"],U["la"]
hull=S["hull"]
B=[("-67","-66"),("170","171"),("-117","-116")]
Q=[(("46","47"),(".8",".9")),(("12","13"),("-3.2","-3.1")),
   (("7","7.1"),("100","101"))]
for i,(x,box,qq) in enumerate(zip(c,B,Q)):
    other=[bb(0),bb(1),a,b,*[p for j,p in enumerate(c)if j!=i]]
    q=hull(other);assert q.degree()==6
    J=q.integral()(1)
    y=x/eta
    lv=la-eta**2*(y-t)*J/th
    assert bb(box[0])<lv<bb(box[1])
    for (_,_,v,*_), (l,h) in zip(U["CASES"][i],qq):
        assert bb(l)<v<bb(h) and abs(v-lv)>bb(60)
    print(f"Original receiver {i+1}: actual head-independent lambda is separated from both exact quadratic values.")
print("No separated ninth at this scalar kernel for any six earlier proper labels in the stated chart.")
