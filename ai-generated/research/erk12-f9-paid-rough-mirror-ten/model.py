"""Exact rooted reduction for the independently anchored 21-equation real system."""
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
from construct import (K,Z,O,H,K3,X,la,r,ev,moments,A0,D,CF,L,old_r,pad,integ,
                       multi,size,I,hor)
T=[1-x for x in X]
a=T[-1]
assert a and la[-1] and T[-2]==2*a
W0=[l*x for l,x in zip(la,T,strict=True)]
pad_rows=[(i,j)for i in range(8)for j in range(i)]
pre=[l*(x-a/2)for l,x in zip(la,T,strict=True)]
ans=[l*x*(x-a)/2 for l,x in zip(la,T,strict=True)]
assert pre[-1] and not ans[-1]
E5=[ev([Z]*i+K3)for i in range(5)]
E4=E5[:4]
H2=list(map(ev,H))
J3=[2*moments([Z]*i+K3,"BBB")for i in range(4)]
J4=[moments(h,"BBBB")for h in H]
lam2=[l*x*x for l,x in zip(la,T,strict=True)]
lam3=[l*x*x*x for l,x in zip(la,T,strict=True)]
def core(u,cv):
    Z0=cv(Z)
    def dot(a,b):return sum((x*y for x,y in zip(a,b,strict=True)),Z0)
    def right(a,B):return [dot(a,c)for c in zip(*B,strict=True)]
    if len(u)!=28:raise ValueError("expected 28 strict taps in the first eight clean rows")
    B=[[Z0]*9 for _ in range(8)]
    for (i,j),v in zip(pad_rows,u,strict=True):B[i][j]=v
    B.append([(cv(ans[j])-sum((cv(pre[i])*B[i][j]for i in range(j+1,8)),Z0))/cv(pre[-1])
              for j in range(8)]+[Z0])
    w=right(list(map(cv,la)),B)
    nu=[cv(x)-v for x,v in zip(W0,w,strict=True)]
    N=right(nu,B)
    Q=right(list(map(cv,lam2)),B)
    F=[dot(nu,list(map(cv,f)))for f in E5]
    for f,j3 in zip(E4,J3,strict=True):
        f=list(map(cv,f))
        F.extend((dot(Q,f)-cv(j3),dot(N,f)))
    rows=[right(Q,B),right(list(map(cv,lam3)),B),right(N,B),
          right([v*cv(t)for v,t in zip(nu,T,strict=True)],B)]
    for f,j4 in zip(H2,J4,strict=True):
        f=list(map(cv,f))
        F.extend(dot(x,f)-cv(j4*c)for x,c in zip(rows,(2,6,0,0),strict=True))
    assert len(F)==21
    return F,B,nu
