"""Independent leaf-graft catalogue; verify the full highest-power literal."""
import json
import sys
from functools import cache
from math import gcd, prod
from pathlib import Path

P, N = 331, 13
src=Path(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name("tableau-331-power32.json"))
t=json.loads(src.read_text())
e,m,a,b=t["exponent"],t["characteristic"],t["A"],t["b"]
assert m==P**e and t["prime"]==P and t["stages"]==N and t["order"]==11
assert len(a)==len(b)==N and all(len(row)==N for row in a)
assert all(0<=x<m for row in [*a,b] for x in row)
assert all(not any(row[i+1:]) for i,row in enumerate(a))
assert a[0][0]==0 and gcd(a[1][1],m)==1
c=[sum(row)%m for row in a]
assert c==t["c"]

@cache
def graft(tree):
    out={tuple(sorted((*tree,())))}
    for i,child in enumerate(tree):
        for th in graft(child):
            out.add(tuple(sorted((*tree[:i],*tree[i+1:],th))))
    return out

@cache
def compute(tree):
    sub=[compute(ch) for ch in tree]
    n=1+sum(z[0] for z in sub)
    g=n*prod(z[1] for z in sub)
    u=[prod(z[2][i] for z in sub)%m for i in range(N)]
    val=g*sum(w*v for w,v in zip(b,u,strict=True))%m
    assert val==1,(n,tree)
    au=[sum(w*v for w,v in zip(row,u,strict=True))%m for row in a]
    return n,g,au

level={()}
counts=[]
for n in range(1,12):
    counts.append(len(level))
    for tree in level:
        assert compute(tree)[0]==n
    if n<11:
        level={v for tree in level for v in graft(tree)}
assert counts==[1,1,2,4,9,20,48,115,286,719,1842]
defect=(12*sum(w*pow(y,11,m) for w,y in zip(b,c,strict=True))-1)%m
assert defect==t["bush12_defect"] and defect%P==125 and gcd(defect,m)==1
print("independent leaf-graft check:",sum(counts),"rooted conditions; characteristic",m)
print("next bush defect:",defect,"; inverse:",pow(defect,-1,m))
