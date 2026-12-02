"""Exact moving forward slope and actual three-contact quotient replay."""
import os
import runpy
from hashlib import sha256
from pathlib import Path
from sympy import QQ
from sympy.polys.fields import field

root = Path(os.environ.get("RK_RESEARCH_DIR", Path(__file__).resolve().parent.parent))
local = Path(__file__).resolve().parent.parent / "erk12-f8-separated-endpoint-ten"
D0 = Path(os.environ.get("RK_LOCAL_CONTROL_DIR", str(local if local.exists() else root / local.name)))
p = D0 / "verify.py"
assert sha256(p.read_bytes()).hexdigest() == "2237b6797207106bf874742c69b887a1a0a650358b8997b9a21e4721d9ce3b9d"
f = runpy.run_path(str(p))

K,a,b,theta = field("a b theta",QQ)
o,z=K(1),K(0)
p = root / "erk-dense-five-four-dirty-contact" / "build.py"
assert sha256(p.read_bytes()).hexdigest() == "1abf52ccc0333d39e9a5491a28157c33a05fa694931cc048e1482a47677462e1"
h=runpy.run_path(str(p))["xy"](a,K(2),None,b_fixed=b,prefix=True)
L,c,d,y=(h[k]for k in ("L","c","d","y"))
dot=h["dt"]; phi=h["nd"]([z,o,y,o/2])
eta=(2*a-1)/a
assert all(h["at"](phi,x)+eta*(x-1)*(x-y)*v==0 for x,v in zip(c,d))
J=[dot(row,[x*x*v for x,v in zip(c,d)])for row in L]
R=[dot(row,[x**4 for x in c])-t**5/5 for row,t in zip(L,c)]
assert J[4]==-a*(2*b-1)/24
assert R[4]/J[4]+eta==-1/(5*a*(2*b-1))
assert -h["I"](phi,theta)/((R[4]/J[4]+eta)*J[4])==-120*h["I"](phi,theta)
assert J[6]/J[4]==y**3*(6*y*y-15*y+10)
print("Exact moving forward alias, nonzero actual eighth slope, 3 clean amplitudes")

F, D, x1, x0, w, n = f["forward"]()
x2=f["O"]; xs=[x0,x1,x2]; ms=[x2,w,n]; X=[1-x for x in xs]
a,Y,_,_=f["scalar_mesh"]()
T=[a*y for y in Y]
dot=f["dot"]; ev=f["ev"]; nodal=f["nodal"]; rank=f["rank"]
s=[x/(m*ev(nodal(xs[:i]+xs[i+1:]),x))for i,(x,m)in enumerate(zip(xs,ms))]
vals=f["vectors"](F)
S=[]
for n,trees in enumerate(f["all_grafts"](7),1):
    if n<6:continue
    for t in trees:
        if max(map(f["size"],t),default=0)>5:continue
        p=[-dot(col,vals(t)) for col in D]+[0]*(n-5)
        p[-1]+=n/f["Q"](f["gamma"](t))
        assert not p[0]
        S.append(p[1:]+[0]*(7-n))
        assert sum(v*ev(p[1:],x)for v,x in zip(s,xs))==0
assert len(S)==48 and rank(S)==5

for U in (T,[f["Z"]]+T):
    M=len(U)
    E=[nodal(U[:i]+U[i+1:]) for i in range(M)]
    chi=[sum(v*ev(p,x)for v,x in zip(s,X))for p in E]
    ep=[ev(p,t)for p,t in zip(E,U)]
    for j in range(M):
        assert sum(d*t**j/q for t,d,q in zip(U,chi,ep))==sum(w*x**j for w,x in zip(s,X))
    for j in range(2,5):
        H=[[sum(t**(k+p)/v for t,v in zip(U,ep))for k in range(M)]for p in range(11-j)]
        assert rank(H)==11-j
    V=[[t**k for t in U] for k in range(M-6)]
    assert rank(V+[chi])==M-5
    print("Exact leading ranks and extra cofactor",M,"on-mesh contacts",sum(x in U for x in X),"dimension",M-5)
