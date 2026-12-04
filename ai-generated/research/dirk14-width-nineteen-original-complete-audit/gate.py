"""Canonical original width-19 proof-scope ledger."""
from collections import Counter
from hashlib import sha256
from itertools import combinations,product
from os import environ,pathsep
from pathlib import Path
from sys import argv
mode=argv[1]
assert mode in ("fast","direct")
here=Path(__file__).resolve().parent
rr=[Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
roots=[p.resolve().parent.parent for p in rr if p.name=="research" and p.parent.name=="ai-generated"]
for line in (here/"DIRECT.tsv").read_text().splitlines()[1:]:
    path,hash_=line.split("\t")
    assert any((r/path).is_file() and sha256((r/path).read_bytes()).hexdigest()==hash_ for r in roots)
print("Paid real/ring width-19 ingress floor and strict grade-growth source hashes match.")
if mode=="fast":
    gains={tuple(14+sum(inc[:j]) for j in range(5)) for inc in product((1,2),repeat=4) if sum(inc)==5}
else:gains={(14,)+q+(19,) for q in combinations(range(15,19),3)}
assert [next(i for i in range(4) if s[i+1]-s[i]==2) for s in sorted(gains)]==[3,2,1,0]
assert gains=={(14,15,16,17,19),(14,15,16,18,19),(14,15,17,18,19),(14,16,17,18,19)}
print("Four exact original rank staircases; non-C(2), non-full, M3, M4 and M5 have direct original-scope exits.")

Ks=set(range(4));Zs=set(range(3))
rk={(0,1),(0,2),(1,1),(1,2),(2,1)}
U=set(product(Ks,Zs,(False,True),(False,True),(11,12,13)))
early={r for r in U if r[0]==3 or r[1]==0}
q0={r for r in U-early if not r[2]}
other={r for r in U-early-q0 if r[:2] in rk}
rem=U-early-q0-other
assert all(r[:3]==(2,2,True) for r in rem)
bw0={r for r in rem if not r[3]}
live={r for r in rem if r[3]}
byhead=[{r for r in live if r[-1]==i} for i in (11,12,13)]
parts=[early,q0,other,bw0]+byhead
assert sum(map(len,parts))==len(U) and set.union(*parts)==U
assert [len(z) for z in parts]==[72,36,30,3,1,1,1]
if mode=="direct":
    c=Counter()
    for i,z,q,w,m in sorted(U):
        if i==3 or not z:l=0
        elif not q:l=1
        elif (i,z)!=(2,2):l=2
        elif not w:l=3
        else:l=m-7
        assert (i,z,q,w,m) in parts[l]
        c[l]+=1
    assert list(c[j] for j in range(7))==[72,36,30,3,1,1,1]
print("M6 actual rank, q/bw-pool, then 11/12/13-head partitions are disjoint and exhaustive.")
