"""Independent check of the first original fifth failure at the rank-eight control."""
from pathlib import Path
from hashlib import sha256
import os,sys
s=Path(os.environ.get("RK_TWO_CUBIC_TEN",str(Path(__file__).resolve().parent.parent/"erk12-f8-two-old-eleven-scalar-two-cubic-ten")))
assert sha256((s/"MANIFEST.sha256").read_bytes()).hexdigest()=="76ffd2e0c17bf160de06aa95e5e307770003c49eb6064e64d4c3135e6b03cc00"
for l in (s/"MANIFEST.sha256").read_text().splitlines():
    h,n=l.split()
    assert sha256((s/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(s))
from two_actual import G,cl,Y,g,p,o,z,L,dot,pool
from math import prod
from itertools import product
v=Y[4];slag=[prod((v-y)/(Y[j]-y)for k,y in enumerate(Y[:4])if j!=k)for j in range(4)]
sign=[]
for W in map("".join,product("LY",repeat=5)):
    rr,c=L[W[1:]]
    if W[0]=='L':rw,sc=[dot(row,rr)for row in G],c/5
    else:rw,sc=[x*a for x,a in zip(cl,rr)],c
    d=[a-w*(y/p)**5 for a,w,y in zip(pool(rw),[sc]*9,Y)]
    e=g[4]*d[4]-dot([g[j]*d[j]for j in range(4)],slag)
    if 0 not in e:sign.append((W,e))
assert sign
W,e=sign[0]
print("true original fifth left-over words separated at r:",len(sign))
print("first separated original word",W,"cofactor defect",e.str(13,radius=False))
