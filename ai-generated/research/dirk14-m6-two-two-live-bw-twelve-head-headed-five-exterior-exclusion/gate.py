#!/usr/bin/env python3
"""Exact simultaneous first-four and fifth exterior coverage in a single real bank."""
import contextlib,io,runpy,json,sys
from pathlib import Path
from hashlib import sha256
from os import environ,pathsep
from fractions import Fraction as Q
mode=sys.argv[1]; direct=mode=="direct"
here=Path(__file__).resolve().parent
roots=[Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
pins=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
name="dirk14-m6-two-two-live-bw-twelve-head-headed-formal-marked-poles-bilateral"
parent=next(r/name for r in roots if (r/name/"SHA256SUMS").is_file() and
            sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==pins[name])
argv=sys.argv[:];sys.path.insert(0,str(parent));sys.argv=[str(parent/"gate.py"),mode]
try:
    with contextlib.redirect_stdout(io.StringIO()) as log:
        data=runpy.run_path(str(parent/"gate.py"))
finally:
    sys.argv=argv;sys.path.pop(0)
assert "All 21856 reflected interval comparisons separated" in log.getvalue()
at,center,val,nonzero,cover,D=[data[k] for k in ("at","center","val","nonzero","root_cover","D")]
old=data["prev"]; oldD=old["D"]
boxes=json.loads((here/"centers.json").read_text())
radius="1e-30"
assert all(len(g)==len(p) for g,p in zip(boxes,data["all_sets"])) and len(boxes)==6
Bpoly=(-2980,8498,-9700,5273,-1360,134)
Cpoly=(27860,-86910,118428,-84654,32847,-6549,526)
Dpoly=(-740,2190,-2826,1677,-455,46)

def cubic(x):
    assert nonzero(x)
    r=x+1/x
    return [3*(2*r-5)*at(Dpoly,r),-at(Cpoly,r),2*(r-2)*at(Bpoly,r),-10*(r-2)**4*(4*r*r-15*r+8)]

def build(nodes):
    a=[val(1)]
    for z in nodes:
        a=[(a[j-1] if j else val(0))-z*(a[j] if j<len(a) else val(0))
           for j in range(len(a)+1)]
    return a

def I(p,x,shift=0):
    return at([val(0)]*(1+shift)+[v/(j+1+shift) for j,v in enumerate(p)],x)

def clocks_vals(x):
    q=x*x-4*x+1
    assert all(nonzero(v) for v in (x,x-1,x+1,x-2,2*x-1,q))
    y=-x*(x+1)/q
    u=-x*(x-2)*(x+1)*(2*x-1)/((x-1)**2*q)
    Vx=x**3*(x-2)/(1-2*x)
    Vy=x**3*(x-2)*(x+1)**2*(5*x*x-14*x+5)/q**4
    S6=2*x**6-10*x**5+21*x**4-30*x**3+21*x*x-10*x+2
    Vu=x**3*(x-2)**3*(x+1)**2*(2*x-1)**2*(5*x*x-14*x+5)*S6/((x-1)**10*q**4)
    z,v=[val(1),x,y,u],[val(1),Vx,Vy,Vu]
    assert all(nonzero(w) for w in z+v) and all(nonzero(q-r) for i,q in enumerate(z) for r in z[:i])
    return z,v

def pair_boxes(i,g,a,f):
    out=[]
    for box in g["boxes"]:
        a0,a1=box["x"]
        if Q(a1):continue
        x=center(a0,old["rx"])
        F2=[f[j]*at(oldD["B2"][j],x) for j in range(6)]
        ts=[center(c0,old["rt"]) for c0,c1 in box["t"] if
            not Q(c1) and not nonzero(at(F2,center(c0,old["rt"])))]
        assert len(ts)==1
        out.append((x,ts[0],-1))
    for m,mb in enumerate(data["mats"][i]):
        for a0,a1 in mb:
            if Q(a1):continue
            x=center(a0,data["radius"])
            z,_=clocks_vals(x)
            out.append((x,a/z[m],m))
    return out

def scalar_gate(x,t,a,f,m,rb):
    z,v=clocks_vals(x);_,_,y,u=z
    i,j=[k for k in range(4) if k!=m][:2]
    h_i=at(f,t*z[i])/v[i]
    h_j=at(f,t*z[j])/v[j]
    assert nonzero(h_j-h_i) and nonzero(t)
    alpha=t*(z[i]*h_j-z[j]*h_i)/(h_j-h_i)
    p=cubic(x)
    assert nonzero(p[-1]) and len(rb)==3
    # No first-four mark permits the additional physical marked fifth.
    if m==-1:
        assert nonzero(at(p,a/(t*y))), (m,"fixed actual a fifth")
    cover(p,rb,radius)
    p3=build([val(0),*z[:2]])
    p4=build([val(0),*z[:3]])
    p5=build([val(0),*z])
    e=[I(p3,L) for L in z[:3]]
    assert all(nonzero(a) for a in e)
    ff=[I(p4,L,1)/e[j] for j,L in enumerate(z[:3])]
    n=0
    for c0,c1 in rb:
        if Q(c1):continue
        w=y*center(c0,radius)
        phi=(6*(1-x)**2*w-x*(1+x))/(5*(1-2*x)*(2-x))
        psi=0
        for a0 in range(3):
            a1,a2=[t for t in range(3) if t!=a0]
            psi+=ff[a0]*(w-z[a1])*(w-z[a2])/((z[a0]-z[a1])*(z[a0]-z[a2]))
        chi=psi-u*(phi-y)
        # Compare the ACTUAL fifth weight/profile without division by chi_2.
        left=I(p5,w)*(t*w-alpha)*at(f,t*z[i])
        right=chi*e[0]*v[i]*at(f,t*w)*(t*z[i]-alpha)
        assert nonzero(left-right), (m,c0,c1,"ordinary fifth ratio")
        n+=1
    return n
real_total=marked_total=count=0
data_counts=[(72,188,26),(66,166,26),(76,176,30),(50,130,22),(60,156,26),(44,108,30)]
for i,(g,b) in enumerate(zip(data["groups"],boxes)):
    a=center(g["a"],data["ra"])
    f=[at(D[j+1:],a) for j in range(6)]
    ps=pair_boxes(i,g,a,f)
    assert len(ps)==len(b)
    n=sum(scalar_gate(x,t,a,f,m,rb) for (x,t,m),rb in zip(ps,b))
    s=sum(m==-1 for x,t,m in ps)
    assert (len(ps),n,s)==data_counts[i]
    print(f"Embedding {i+1}: {len(ps)} full cubic boxes, {s} fixed-marked fifth tests, {n} real ordinary fifth-amplitude tests; none survives.",flush=True)
    real_total+=n; marked_total+=s;count+=len(ps)
assert (count,marked_total,real_total)==(368,160,924)
print("All 368 cubic root sets covered, all 160 marked and 924 regular fifth gates excluded.")
