"""Exact F9 head facts used by the single transmitting off-contact veto."""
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
from construct import K,Z,O,A0,D,CF,K3,H,pad,rank,hor,d,multi,size,sig
from kernel import f_norm
rows=[];ranks=[]
for n,T in enumerate(multi(11)[1:],1):
    for t in T:
        if any(size(u)>4 for u in t):continue
        f=pad([-d(a,f_norm(t))for a in D],11)
        f[n-1]+=O
        assert all(not hor(f,x)for x in (Z,O,sig))
        if any(f)and (not rows or rank([*rows,f])>len(rows)):rows.append(f)
    if n>=6:ranks.append(len(rows))
assert ranks==[2,4,5,6,7,8]
assert rank([pad(f,6)for f in H])==2
assert all(not hor(f,c)for f in H for c in (Z,O,sig))
for i in range(2,7):
    assert any(3*d(A0[i],f_norm(t)[:i])!=CF[i]**3 for t in multi(3)[3])
print("Original safe-source ranks 2/4/5/6/7/8; actual H6 dimension two")
print("Each of the five original rough rows has a genuine cubic incoming discrepancy")
