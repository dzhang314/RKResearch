from contextlib import redirect_stdout
from io import StringIO
from hashlib import sha256
from pathlib import Path
from runpy import run_path
from math import prod
from functools import lru_cache

p=Path(__file__).resolve().parents[1]/"dirk14-order-six-cubic-reverse-rank-four-old"/"replay.py"
assert sha256(p.read_bytes()).hexdigest()=="621f2c4e967e25ec79597da2558dad2509e9f79aae459fc89003deab93b6ec4b"
buf=StringIO()
with redirect_stdout(buf):m=run_path(str(p))
assert buf.getvalue()==p.with_name("expected.txt").read_text()
bb,Z,O,nz,check,Q,form,solve,dot,tr,tree=[m[k]for k in
    ("bb","Z","O","nz","check","Q","form","solve","dot","tr","tree")]
C=m["D"]
hc=m["hc"]
t=bb(Q(1,2))
assert all(abs(t-x).lower()>bb(".05")for x in C)
M=[[x**j for x in C]for j in range(6)]+[hc,[x*h for x,h in zip(C,hc,strict=True)]]
r=solve(M,[t**(j+1)/(j+1)for j in range(6)]+[Z,Z])
for L,z in zip(M,[t**(j+1)/(j+1)for j in range(6)]+[Z,Z],strict=True):check(dot(L,r)-z)
check(r[0]-bb(Q(15,256)))
check(r[7]-bb(Q(1,32)))
assert bb("-.068281")<r[5]<bb("-.068279")
A=m["A8"]+[r+[Z]]
D=C+[t]
@lru_cache(None)
def phi(T):
    if not T:return [O]*9
    return [prod(L,start=O)for L in zip(*([dot(a,phi(u))for a in A]for u in T),strict=True)]
F6,F7=[],[]
for n in range(1,8):
    for T in tree["trees"](n):
        L=[z-bb(Q(n,tree["den"](T)))*x**(n-1)for z,x in zip(phi(T),D,strict=True)]
        if n<=6:
            F6.append(L)
            check(L[-1])
        F7.append(L)
assert len(F6)==37 and len(F7)==85
T=((((),()),(),()),)
assert tree["den"](T)==126
fail=phi(T)[-1]-t**6/18
check(fail+bb(Q(5,43776)))
assert fail<bb("-1e-4")
f4=[L+[Z]for L in m["V"]]
M4=tr(f4)
r4,ids,js,_=form(M4,4)
assert r4==4 and js==list(range(4))
for L in F6:
    a=solve([M4[i]for i in ids[:4]],[L[i]for i in ids[:4]])
    for x,y in zip(M4,L,strict=True):check(y-dot(x,a))
assert form(tr(F7),7)[0]==7
assert form(tr([[x**j for x in D]for j in range(6)]+f4),9)[0]==9
print("Nine actual old rows: pure through six at the new clock 1/2, paid P5, and strict original size-seven failure -5/43776.")
print("Literal zero-output old donor tapped; F6/F7=4/7 and actual first-nine P5+F6 detector rank nine.")
