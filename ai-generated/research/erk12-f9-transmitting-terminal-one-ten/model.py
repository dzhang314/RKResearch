"""Exact 14-equation resonance for a transmitting mirror and clean clock one."""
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
from construct import (K,Z,O,H,K3,r,moments,A0,D,CF,old_r,pad,integ,multi,size,I,
                       hor,jet,integral,d)
from build import pmul
X=list(map(K,("1/12","1/6","1/4","5/12","1/2","2/3","5/6")))
P8=pmul(K3,jet(X))
gp=integral(P8)
assert gp
X.extend((integral([Z]+P8)/gp,O))
assert all(x not in CF for x in X[:-1])and len(set(str(x.pack())for x in X))==9
nodes=[Z,O,CF[8],*X[:-1]]
L=[]
for i,x in enumerate(nodes):
    p=jet(nodes[:i]+nodes[i+1:])
    L.append(integral(p)/hor(p,x))
assert all(L)
assert all(d(L,[x**j for x in nodes])==O/(j+1)for j in range(12))
la=L[3:]+[K("1/8")]
L[1]-=la[-1]
def ev(f):return [hor(f,x)for x in X]

T=[1-x for x in X]
t=1-r
tap=-t/la[-1]
W0=[l*x for l,x in zip(la,T,strict=True)]
pads=[(i,j)for i in range(8)for j in range(i)]
pre=[l*(x-t)for l,x in zip(la,T,strict=True)]
ans=[l*x*(x/2-t)for l,x in zip(la,T,strict=True)]
assert pre[-1] and not ans[-1] and tap
E4=[ev([Z]*i+K3)for i in range(4)]
H2=list(map(ev,H))
J3=[2*moments([Z]*i+K3,"BBB")for i in range(4)]
J4=[moments(h,"BBBB")for h in H]
lam2=[l*x*x for l,x in zip(la,T,strict=True)]
lam3=[l*x*x*x for l,x in zip(la,T,strict=True)]
def core(u,cv):
    Z0=cv(Z)
    def dot(a,b):return sum((x*y for x,y in zip(a,b,strict=True)),Z0)
    def right(a,B):return [dot(a,c)for c in zip(*B,strict=True)]
    if len(u)!=28:raise ValueError("expected 28 strict taps")
    B=[[Z0]*9 for _ in range(8)]
    for (i,j),v in zip(pads,u,strict=True):B[i][j]=v
    B.append([(cv(ans[j])-sum((cv(pre[i])*B[i][j]for i in range(j+1,8)),Z0))/cv(pre[-1])
              for j in range(8)]+[Z0])
    w=right(list(map(cv,la)),B)
    nu=[cv(x)-v for x,v in zip(W0,w,strict=True)]
    N=right(nu,B)
    Q=right(list(map(cv,lam2)),B)
    F=[]
    for f,j3 in zip(E4,J3,strict=True):
        f=list(map(cv,f))
        F.extend((dot(Q,f)-cv(j3),dot(nu,f)))
    rows=[right(list(map(cv,lam3)),B),right(Q,B),N]
    for f,j4 in zip(H2,J4,strict=True):
        f=list(map(cv,f))
        F.extend(dot(x,f)-cv(j4*c)for x,c in zip(rows,(6,2,0),strict=True))
    assert len(F)==14
    return F,B,nu
