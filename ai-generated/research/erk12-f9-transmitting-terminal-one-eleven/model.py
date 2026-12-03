"""Exact two-tail causal and 22-equation terminal-one order-eleven resonance."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction
import json,os,sys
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
mesh=json.loads((here/"root.json").read_text())["mesh"]
assert len(mesh)==7
X=[K(str(Fraction(k)))for k in mesh]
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
a=T[7]
b0=2*t*a/3
tap=-t/la[-1]
W0=[l*x for l,x in zip(la,T,strict=True)]
pads=[(i,j)for i in range(7)for j in range(i)]
pre1=[l*(x-t)for l,x in zip(la,T,strict=True)]
pre2=[l*(x*x-b0)for l,x in zip(la,T,strict=True)]
ans1=[l*x*(x/2-t)for l,x in zip(la,T,strict=True)]
ans2=[l*x*(x*x/3-b0)for l,x in zip(la,T,strict=True)]
det=pre1[7]*pre2[8]-pre2[7]*pre1[8]
assert det==la[7]*la[8]*t*a*a/3 and det and tap
assert not ans1[-1]and not ans2[-1]
penult=ans1[7]/pre1[8]
assert ans2[7]==pre2[8]*penult
E5=[ev([Z]*i+K3)for i in range(5)]
E4=E5[:4]
H2=list(map(ev,H))
J5=[moments(h,"BBBBB")for h in H]
lam3=[l*x**3 for l,x in zip(la,T,strict=True)]
lam4=[l*x**4 for l,x in zip(la,T,strict=True)]
def core(u,cv):
    Z0=cv(Z)
    def dot(a,b):return sum((x*y for x,y in zip(a,b,strict=True)),Z0)
    def right(a,B):return [dot(a,c)for c in zip(*B,strict=True)]
    if len(u)!=23:raise ValueError("expected 21 strict taps and two covector coefficients")
    B=[[Z0]*9 for _ in range(7)]
    for (i,j),v in zip(pads,u[:21],strict=True):B[i][j]=v
    e1=[cv(ans1[j])-sum((cv(pre1[i])*B[i][j]for i in range(j+1,7)),Z0)for j in range(7)]
    e2=[cv(ans2[j])-sum((cv(pre2[i])*B[i][j]for i in range(j+1,7)),Z0)for j in range(7)]
    B.append([(q*cv(pre2[8])-p*cv(pre1[8]))/cv(det)for q,p in zip(e1,e2,strict=True)]+[Z0,Z0])
    B.append([(cv(pre1[7])*p-cv(pre2[7])*q)/cv(det)for q,p in zip(e1,e2,strict=True)]+[cv(penult),Z0])
    w=right(list(map(cv,la)),B)
    nu=[cv(x)-v for x,v in zip(W0,w,strict=True)]
    N=right(nu,B)
    Q=right(list(map(cv,lam3)),B)
    F=[dot(nu,list(map(cv,f)))for f in E5]+[dot(N,list(map(cv,f)))for f in E4]
    rows=[right(list(map(cv,lam4)),B),right(N,B),
          right([v*cv(x)for v,x in zip(nu,T,strict=True)],B)]
    for f,j5 in zip(H2,J5,strict=True):
        f=list(map(cv,f))
        F.extend(dot(row,f)-cv(j5*c)for row,c in zip(rows,(24,0,0),strict=True))
    beta,gamma=u[-2:]
    alpha=cv(-t*a*a/2)-beta*cv(a)
    F.extend(Q[j]-cv(lam4[j]/4)-(alpha+beta*cv(T[j]))*nu[j]-gamma*N[j]for j in range(7))
    assert len(F)==22
    return F,B,nu
