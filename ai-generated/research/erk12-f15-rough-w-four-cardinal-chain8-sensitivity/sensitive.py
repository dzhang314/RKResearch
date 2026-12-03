"""Actual chain-eight read on the proved low+safe manifold, with outward derivatives."""
import json,sys
from hashlib import sha256
from pathlib import Path
from os import environ
from itertools import combinations
from flint import arb_mat
P=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",P.parent))
G=R/"erk12-f15-rough-w-four-cardinal-order11-gate"
if not G.exists():G=P.parent/G.name
m=(G/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()=="4d4fc0158d12cc107671a3bb0078da4cfcb10b4546744bf23fa655d21895a63d"
for ln in m.decode().splitlines():
    h,n=ln.split()
    assert sha256((G/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(G))
import quad
sys.path.pop(0)
import bound as bd
from rough import val,I,nodal,dot,sol2,eq,c2root

def early_p8(U,G,o):
    """Exact original chain6 through F9, in normalized old coordinates."""
    z=o*0
    rho,u,x0,y0,a,b,h,e,c,w,th,dp=U
    s,x,y=u/rho,x0/rho,y0/rho
    raw=(R/"erk11-fourteen-joint-positive-shifts"/"opening.json").read_bytes()
    assert sha256(raw).hexdigest()=="cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8"
    q=json.loads(raw)
    def ev(v):
        p,k=[val([o*bd.ar(a)for a in t],th)for t in v]
        return p/k
    A=[[ev(v)/th for v in Row]for Row in q["A"]]
    D=[[th**i*ev(v)for v in Row]for i,Row in enumerate(q["Pi"])]
    a0=(12*th*th-45*th+40)/(15*(th-2)**2);b0=2/th
    v0=th*a0;omega=v0**3*(3*v0*v0-15*v0+20)/16
    Q0=nodal([z,z,o,o])
    ll=[]
    for j in range(3):
        p=[(i+1)*u for i,u in enumerate(([z]*j+Q0)[1:])]
        ll.append(val(p,a0)-omega*val(p,b0))
    ss=(s*ll[1]-ll[2])/(s*ll[0]-ll[1])
    P9=nodal([z,z,o,o,s,ss])
    P9=[(i+1)*v for i,v in enumerate(P9[1:])]
    dd=val(P9,s);P9=[v/dd for v in P9]
    E=lambda D,t:[val(p,t)for p in zip(*D,strict=True)]
    A.append([I(p,s,o)for p in zip(*D,strict=True)])
    q9=[-v for v in E(D,s)]+[o]
    D9=[[(D[i][j]if i<len(D) and j<8 else z)+P9[i]*q9[j]for j in range(9)]
        for i in range(len(P9))]
    F=[o]*9
    for i in range(5):F=[dot(r,F[:len(r)])for r in A]
    a=(x**5/120-dot(E(D9,x),F))
    b=(y**5/120-dot(E(D9,y),F))
    f,g=G["pSrc"]
    v,d=sol2([val(f,x),val(f,y)],[val(g,x),val(g,y)],[a,b])
    return -rho**5*v[1]

def run(emit=True):
    U,G=quad.read()
    bd.N=11
    X=bd.lift(U[:-1])
    d,_=c2root(X,bd.J(bd.O),1)
    f,g=eq(X+[d],bd.J(bd.O),True)
    piv=[0,9,2];free=[i for i in range(11)if i not in piv]
    J=arb_mat([[h.d[i]for i in piv]for h in f[:3]])
    L=arb_mat([[-h.d[i]for i in free]for h in f[:3]])
    D=J.solve(L)
    def proj(h,k):return h.d[free[k]]+sum(h.d[i]*D[j,k]for j,i in enumerate(piv))
    p8=early_p8(X+[d],g,bd.J(bd.O))
    quad.tableau.read=quad.read
    # The old bank read is independent of the formula for p8.
    # Reset the old 3-component checker only while reconstructing it.
    bd.N=3
    FF,DD,*_=quad.tableau.front()
    uu=()
    for _ in range(6):uu=(uu,)
    v0=quad.phi_stage(FF)(uu)
    quad.tableau.zr(p8.x-dot(DD[8],v0))
    bd.N=11
    r=p8*f[4]
    assert r.x>bd.ar("8.81e-7") and r.x<bd.ar("8.82e-7")
    yy=[r]+f[5:]
    C=[[proj(h,k)for k in range(8)]for h in yy]
    name=("rho","u","x","y","a","b","h","e","z","w","Theta")
    def minor(I):return arb_mat([[row[i]for i in I]for row in C]).det()
    W=max(combinations(range(8),4),key=lambda L:abs(minor(L)).lower())
    mm=minor(W)
    assert 0 not in mm
    k=max(range(8),key=lambda k:abs(C[0][k]).lower())
    assert 0 not in C[0][k]
    print("actual displayed chain8 read",r.x.str(18),"; true chain7 leading coefficient",p8.x.str(18))
    for j,i in enumerate(free):
        print("earned manifold adaptive derivative",name[i],*[row[j].str(13)for row in C],"unscaled E2",proj(f[4],j).str(14),"p8",proj(p8,j).str(13))
    print("parked C/H/mixed and scalar together, independent steering minor",
          *[name[free[i]]for i in W],mm.str(18))
    print("largest absolute chain response",name[free[k]],C[0][k].str(17))
    print("on that direction the unscaled E2 instead has derivative",proj(f[4],k).str(17))
    return C,free

if __name__=="__main__":run()
