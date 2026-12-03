"""Exact F9 source and Jacobi mismatch ingredients for the terminal-one veto."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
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
from construct import K,Z,O,A0,D,CF,H,K3,pad,rank,hor,d,multi,size,sig,integ,kbox,I
from kernel import f_norm
from build import pmul
assert all(any(3*d(A0[i],f_norm(t)[:i])!=CF[i]**3 for t in multi(3)[3])for i in range(2,7))
mu=hor(integ(H[0]),sig)
assert hor(integ(H[0]),O)==O
A=[]
for t in multi(6)[6]:
    f=pad([-d(a,f_norm(t))for a in D],6)
    f[-1]+=O
    g=integ(f)
    assert hor(g,sig)==mu*hor(g,O)
    A.append(f)
assert rank(A)==rank(A+[pad(f,6)for f in H])==2
rows=[];ranks=[]
for n,T in enumerate(multi(11)[1:],1):
    for t in T:
        if any(size(u)>4 for u in t):continue
        f=pad([-d(a,f_norm(t))for a in D],11)
        f[n-1]+=O
        assert all(not hor(f,x)for x in (Z,O,sig))
        if any(f)and(not rows or rank([*rows,f])>len(rows)):rows.append(f)
    if n>=6:ranks.append(len(rows))
assert ranks==[2,4,5,6,7,8]
jk=[F(-1,2),F(1)]
j2=pmul(list(map(K,jk)),list(map(K,jk)))
j4=pmul(j2,j2)
f=pmul(list(map(K,jk)),[a-K("5/22")*(j2[i]if i<3 else Z)+(K("5/528")if i==0 else Z)
                      for i,a in enumerate(j4)])
assert len(f)==6 and f[-1]==O and hor(f,O)==K("1/132")
for j in range(5):
    assert not sum((u/K((i+j+2)*(i+j+3))for i,u in enumerate(f)),Z)
ratio=sig*hor(f,sig)/hor(f,O)
assert kbox(mu)>I("0.0403")and kbox(ratio)<I("-0.0208")
assert mu!=ratio
print("Original six- and safe-source ranks 2/4/5/6/7/8, five live rough cubic shapes")
print("Actual primitive mean ratio > .0403, normalized degree-five Jacobi ratio < -.0208")
