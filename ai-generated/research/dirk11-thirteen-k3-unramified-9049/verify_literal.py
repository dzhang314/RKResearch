"""Independent leaf-graft verification of a supplied literal from replay.mjs."""
from functools import cache
from math import factorial
from pathlib import Path
import json
import sys

from flint import fmpz_mod_poly_ctx

t=json.loads(Path(sys.argv[1]).read_text())
p,e=t["prime"],t["exponent"]
assert p==9049 and e in (1,2,3,4)
m=p**e
ring=fmpz_mod_poly_ctx(m)
mod=ring(t["modulus"])
assert mod.degree()==360 and mod[360]==1
def c(x):
    assert isinstance(x,list) and len(x)<=360 and all(0<=v<m for v in x)
    return ring(x)
a=[[c(x) for x in r] for r in t["A"]]
b=list(map(c,t["b"]))
clocks=list(map(c,t["c"]))
assert len(a)==len(b)==len(clocks)==13 and all(len(r)==13 for r in a)
assert all(not any(r[i+1:]) for i,r in enumerate(a))
assert a[0][0]==0 and a[1][1].inverse_mod(mod)*a[1][1]%mod==1
assert [sum(r,ring.zero()) for r in a]==clocks and clocks[1]==clocks[4]
sparse=[[(j,v) for j,v in enumerate(r) if v] for r in a]
nz=[(j,v) for j,v in enumerate(b) if v]

def act(u):
    return [sum((v*u[j] for j,v in row),ring.zero())%mod for row in sparse]

@cache
def graft(tree):
    out={tuple(sorted((*tree,())))}
    for i,s in enumerate(tree):
        for v in graft(s):
            out.add(tuple(sorted((*tree[:i],v,*tree[i+1:]))))
    return out

@cache
def read(tree):
    terms=[read(ch) for ch in tree]
    n=1+sum(x[0] for x in terms)
    f=n
    for row in terms:
        f*=row[1]
    u=[ring.one() for _ in range(13)]
    for _,_,child in terms:
        u=[x*y%mod for x,y in zip(u,child,strict=True)]
    assert (f*sum((v*u[j] for j,v in nz),ring.zero()))%mod==1,tree
    return n,f,act(u) if n<11 else None

level={()}
counts=[]
for i in range(1,12):
    counts.append(len(level))
    for t in level:
        assert read(t)[0]==i
    if i<11:
        level={r for t in level for r in graft(t)}
assert counts==[1,1,2,4,9,20,48,115,286,719,1842]
u=[ring.one()]*13
for _ in range(11):
    u=act(u)
defect=(factorial(12)*sum((v*u[j] for j,v in nz),ring.zero())-1)%mod
assert defect*defect.inverse_mod(mod)%mod==1
print(f"9049^{e}: independent leaf-graft check of 3047 conditions and unit tall defect.")
