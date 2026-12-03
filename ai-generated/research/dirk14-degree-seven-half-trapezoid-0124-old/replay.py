#!/usr/bin/env python3
"""Twelve actual old rows from half-trapezoid branches 0,1,2,4."""
from pathlib import Path
from runpy import run_path
from sympy import Rational as Q, Matrix, symbols, cancel
from math import prod
from functools import lru_cache
from hashlib import sha256
old=Path(__file__).resolve().parent.parent/"dirk14-degree-seven-half-trapezoid-old"/"replay.py"
assert sha256((old.parent/"SHA256SUMS").read_bytes()).hexdigest()==(
    "dd16c665a825f6554c46d432f0f6b9e9b2fdedead0cb5fc0d58447b46dd37e3b")
assert sha256(old.read_bytes()).hexdigest()==(
    "3aa73a7af444201adb1c3720134ba4af8f7b8825007df71e29804f6d15b7cd5f")
m=run_path(str(old))
Z,O=Q(0),Q(1)
lengths=[0,1,2,4]
steps=[Q(2,2*z+1)for z in lengths]
ls=[prod(-b*b/(a*a-b*b) for b in steps if a!=b)for a in steps]
rows,c,h,g=[[Z]],[Z],[Z],[Z]
w=[sum(a*l/2 for a,l in zip(steps,ls))]
for z,a,ll in zip(lengths,steps,ls):
    start=len(c)
    for k in range(1,z+1):
        rows.append([a/2]+[Z]*(start-1)+[a]*(k-1)+[a/2])
        c.append(k*a);h.append(k*a**3/6);g.append(k*a**5/6)
        w.append(a*ll)
rows.append(w+[Z]); c.append(O);h.append(Z);g.append(Z)
assert len(rows)==9
assert c==[0,Q(2,3),Q(2,5),Q(4,5),Q(2,9),Q(4,9),Q(2,3),Q(8,9),1]
assert h[1]!=h[6] and g[1]!=g[6]
rank=m['rank'];ft=m['col_values'];dot=m['dot'];target=m['target'];act=m['act']
C=[ft(x,y,z)for x,y,z in zip(c,h,g,strict=True)]
A=Matrix(C)
x=symbols('x')
vv=A.nullspace()
assert A.rank()==9 and len(vv)==1
p=dot(ft(x,0,0),list(vv[0]))
assert cancel(p-8*x*(x-1)*(63*x**3-77*x**2+23*x-1)/891)==0
def clean(z,prior=()):
    L=Matrix(C+[ft(z,Z,Z)]).T
    b=list(target(z,Z,Z))
    for x,a in prior:
        b=[v-a*k for v,k in zip(b,ft(x,Z,Z))]
    q=list(L.inv()*Matrix(b))
    return q[:-1]+[a for x,a in prior]+q[-1:]
for v in [Q(1,8),Q(1,3),Q(9,10)]:
    assert p.subs(x,v)
    rows.append(clean(v,[(a,Z)for a in c[9:]]))
    c.append(v); h.append(Z);g.append(Z)

@lru_cache(None)
def phi(tr):
    if not tr:return [O]*12
    return [prod(A0)for A0 in zip(*(act(rows,phi(t))for t in tr))]
cnt=0; F=[]; sizes=[]; ranks=[]
for j in range(1,9):
    for tr in m['trees'](j):
        y=phi(tr); z=[a-b**(j-1)*Q(j,m['den'](tr))for a,b in zip(y,c)]
        assert all(not z[k]for k in ((0,8,9,10,11)if j<=7 else (0,8)))
        F.append(z);cnt+=1
    sizes.append(cnt)
    ranks.append(rank(F))
    if j in (6,7):
        B=[[a*b**k for a,b in zip(h,c)]for k in range(3)]+[g]
        if j==7:
            B += [[y*x**3 for x,y in zip(c,h)],[x*y for x,y in zip(c,g)]]
        assert rank(B)==rank(B+F)==ranks[-1]


assert sizes==[1,2,4,8,17,37,85,200] and ranks==[0,0,0,1,2,4,6,10]
assert all(len(L)==i+1 for i,L in enumerate(rows))
D=Matrix(m['columns'](c,h,g,7)).T
assert D.det()
d=[x**3*y for x,y in zip(c,h)]
cg=[x*y for x,y in zip(c,g)]
D0=[a-b**7/7 for a,b in zip(act(rows,[x**6 for x in c]),c)]
for vec in (D0,act(rows,d),act(rows,cg)):
    assert vec[0]==vec[8]==0
cs=m["columns"](c,h,g,5)[6:]+[[x**j*y for x,y in zip(c,h)]for j in (3,4,5)]
assert rank([v[:9] for v in cs])==7
print("Literal 12 old rows, two distinct dirty states at 2/3, full degree-seven decoder.")
print("All 200 original rooted profiles checked; F6/F7/F8 ranks 4/6/10 and inherited prints zero.")
