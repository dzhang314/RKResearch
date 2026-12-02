#!/usr/bin/env python3
"""All six actual opposite old scales versus both exact fifth-delay eighth heights."""
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from math import prod
from pathlib import Path
from flint import arb,arb_poly,arb_mat,ctx

BASE=Path(__file__).resolve().parents[1]
def load(name,digest,namespace):
    q=BASE/name; pin=q/"SHA256SUMS"
    assert sha256(pin.read_bytes()).hexdigest()==digest
    for row in pin.read_text().splitlines():
        h,p=row.split(maxsplit=1)
        assert sha256((q/p).read_bytes()).hexdigest()==h
    s=spec_from_file_location(namespace,q/"replay.py")
    m=module_from_spec(s); s.loader.exec_module(m);return m
F=load("dirk14-null-restore-fifth-delay-eight",
       "7d79a0584bcf58a98f744ec466ef1c41aa5adfe54a4f2d47480d411cf923244e","literal_late")
A=load("dirk14-eight-old-quartic-opposite-a",
       "6b2460ed3f04e550dbc47ce8b23fc68afec69ea6e1a2f432d6cfcf5f25a840eb","physical_old")
O,Z=arb(1),arb(0)
X=arb_poly([Z,O])
dot=lambda a,b:sum((x*y for x,y in zip(a,b)),Z)
mom=lambda p:p.integral()(O)
nz=lambda t:0 not in t
def sign(t):
    assert nz(t)
    return "+" if t>0 else "-"
def resultant(f,g):
    m,n=len(f)-1,len(g)-1
    assert (m,n)==(4,5) and nz(f[m]) and nz(g[n])
    return arb_mat([
        [f[m+i-j] if 0<=m+i-j<=m else Z for j in range(m+n)]for i in range(n)
    ]+[
        [g[n+i-j] if 0<=n+i-j<=n else Z for j in range(m+n)]for i in range(m)
    ]).det()

def proof():
    h=F.exact()
    aa,a,ss=A.all_scales()
    ctx.dps=205
    yy=[O,*map(h.cv,h.Y[2:7])]
    hh=[[h.cv(v)/2,*map(h.cv,h.H[2:7])]for v in h.hexact]
    assert len(yy)==6 and all(nz(t)for t in yy) and all(nz(t)for r in hh for t in r)
    assert all(nz(v-u)for j,v in enumerate(yy)for u in yy[:j])
    out=[]
    for idx,s in enumerate(ss,1):
        W=X*arb_poly.from_roots([O,1-s,1-a*s])
        I=[mom(W*X**j)for j in range(10)]
        gram=arb_mat([[I[i+j]for j in range(3)]for i in range(3)])
        assert nz(gram.det())
        inv=gram.inv()
        base=list(inv*arb_mat([[-x]for x in I[3:6]]))
        cc=[-I[j+3]-dot(I[j:j+3],base)for j in range(3,7)]
        assert nz(cc[0])
        M=[list(inv.transpose()*arb_mat([[x]for x in I[j:j+3]]))for j in range(3,7)]
        rs=[]
        for hs in hh:
            ell=[t/(h*prod(t-x for j,x in enumerate(yy)if j!=i))
                 for i,(t,h) in enumerate(zip(yy,hs))]
            m=[dot(ell,[t**j for t in yy])for j in range(7)]
            A0=[arb_poly([r*q for r,q in zip(t,m[:3])]+[Z]*(j-3)+[-m[j]])
                for t,j in zip(M,range(3,7))]
            f=A0[0]*cc[1]-A0[1]*cc[0]
            g=A0[0]*cc[2]-A0[2]*cc[0]
            d=resultant(f,g)
            rs.append(sign(d))
        out.append(tuple(rs))
        print("Old scale",idx,"strict signed Gram/pivot; resultant signs for two actual heights:",*rs)
    assert out==[("-","+"),("+","+"),("-","+"),("-","+"),("-","+"),("-","-")]
    print("All twelve fixed old-scale/late-height scalar cases excluded for every eta and amplitude.")

if __name__=="__main__":
    proof()
