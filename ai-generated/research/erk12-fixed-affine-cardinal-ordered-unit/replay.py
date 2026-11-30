"""Dependency-free check of both exact polynomial identities and all 20 ordered residue pairs."""
from itertools import permutations
import json
from pathlib import Path

cert=json.loads(Path(__file__).with_name('certificate.json').read_text())
def C(n): return {(0,0):n} if n else {}
s={(1,0):1}
t={(0,1):1}
def add(*parts):
    out={}
    for a in parts:
        for ij,n in a.items():
            out[ij]=out.get(ij,0)+n
    return {k:v for k,v in out.items() if v}
def scale(c,a): return {k:c*v for k,v in a.items() if c*v}
def mul(a,b):
    out={}
    for (i,j),u in a.items():
        for (k,l),v in b.items():
            out[i+k,j+l]=out.get((i+k,j+l),0)+u*v
    return {k:v for k,v in out.items() if v}
def prod(*parts):
    out=C(1)
    for a in parts: out=mul(out,a)
    return out
def P(name): return {(i,j):c for i,j,c in cert[name]}
def divlin(c): # (x-y) divided difference of the specified global univariate polynomial
    return add(*({(i-1-j,j):v} for i,v in enumerate(c) for j in range(i)))
def univar(x,c):
    y={}
    for u in reversed(c): y=add(C(u),mul(x,y))
    return y
cs=(
    (20*132**3,-120*132**2,300*132,-330,1),
    (-120*132**2,300*132,-330,1),
    (300*132,-330,1),
    (-330,1),
)
q=[univar(t,c) for c in cs]
u=[scale(c,v) for c,v in zip((20,10,5,2),q)]
diff=[scale(c,divlin(v)) for c,v in zip((30,20,15,12),cs)]
Dcoeff=(-132**4,20*132**3,-120*132**2,300*132,-330,1)
dt=univar(t,Dcoeff)
qt=add({(4,0):1},*(mul({(j,0):1},qj) for j,qj in enumerate(q)))
def xmul(v):
    return [add(v[i-1] if i else {},scale(-1,mul(v[3],q[i]))) for i in range(4)]
pms=list(permutations(range(4)))
def sign(m): return (-1)**sum(m[i]>m[j] for i in range(4) for j in range(i+1,4))
cols=[u,xmul(u),diff,xmul(diff)]
det=add(*(scale(sign(m),prod(*(cols[j][m[j]] for j in range(4)))) for m in pms))
assert det==P('det')
assert det==add(P('reduced'),mul(P('quotS'),qt),mul(P('quotT'),dt))
assert add(mul(P('reduced'),P('unit')),mul(P('relS'),qt),mul(P('relT'),dt))==C(cert['target'])
assert cert['target']!=0
p=181
roots=[167,13,66,119,146]
def ev(c,z,w): return sum(v*z**i*w**j for (i,j),v in c.items())%p
assert len(set(roots))==5 and 0 not in roots and all(ev(dt,0,a)==0 for a in roots)
norm=1
for a in roots:
    for b in roots:
        if a==b: continue
        assert ev(qt,a,b)==0
        r=ev(det,a,b)
        assert r!=0
        norm=norm*r%p
assert norm==cert['det_mod181']==8
print('integer identities checked; 20 residue components are units, product',norm)
