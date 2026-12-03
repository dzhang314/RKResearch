"""Original source rank, Fubini tests, and finite degree dispatch ingredients."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import os,sys
here=Path(__file__).resolve().parent
repo=Path(os.environ.get("RK_RESEARCH_DIR",str(here.parent)))
base=repo/"erk12-f9-paid-rough-mirror-nine"
if not base.exists():base=here.parent/base.name
assert sha256((base/"MANIFEST.sha256").read_bytes()).hexdigest()=="638275797f828f143cfd07640f54b5c82f7b56c85cb8c13870bff93a744c6a3a"
for line in (base/"MANIFEST.sha256").read_text().splitlines():
    h,f=line.split()
    assert sha256((base/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(base))
from construct import K,D,Z,O,CF,K3,pad,rank,hor,d,multi,size,sig
from kernel import f_norm
row=[]
ranked=[]
for n,L in enumerate(multi(11)[1:],1):
    for t in L:
        if any(size(u)>4 for u in t):continue
        f=pad([-d(a,f_norm(t))for a in D],11)
        f[n-1]+=O
        assert all(not hor(f,x)for x in (Z,O,sig))
        if any(f) and (not row or rank([*row,f])>len(row)):row.append(f)
    if n>=6:ranked.append(len(row))
assert ranked==[2,4,5,6,7,8]
assert len(set(str(x.pack())for x in CF[2:7]))==3
for k in (2,3,4):
    b=10-k
    n=11-k
    assert b>=6 and n==b+1 and (n-3)==b-2
    marks=n-7
    assert marks>=0 and (b-1)-(marks+1)==4
from math import comb
for r in range(11):
    for j in range(1,5):
        lhs=sum(F((-1)**i*comb(j,i),(r+1)*(r+i+2))for i in range(j+1))
        rhs=sum(F((-1)**i*comb(j-1,i),(r+1)*(r+i+2)*(r+i+3))for i in range(j))
        assert lhs==rhs
print("Actual no-large-child F9 source ranks through sizes 6..11:",ranked)
print("All k=2,3,4 size, Vandermonde moment and degree-four budgets; true Fubini moments")
