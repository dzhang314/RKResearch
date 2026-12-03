#!/usr/bin/env python3
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
from os import environ,pathsep
import contextlib,io,runpy,sys
mode=sys.argv[1];direct=mode=="direct"
here=Path(__file__).resolve().parent
roots=[Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
pins=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
def pin(name):
    return next(r/name for r in roots if (r/name/"SHA256SUMS").is_file() and
                sha256((r/name/"SHA256SUMS").read_bytes()).hexdigest()==pins[name])
parent=pin("dirk14-m6-two-two-live-bw-twelve-head-headed-formal-marked-poles-bilateral")
field=pin("dirk14-m6-two-two-live-bw-twelve-head-nonformal-shared-four-inverse-poles")
if direct:
    sys.path.insert(0,str(field))
    try:from direct_rf import R
    finally:sys.path.pop(0)
    X=R([0,1]); q=X*X-4*X+1;Y=-X*(X+1)/q
    a=5*X**3-6*X*X+4*X-1;b=X**3-4*X*X+6*X-5;c=X*X-3*X+1
    vals=[R(1),X,Y]; ph=lambda z: (6*(1-X)**2*z-X*(X+1))/(5*(1-2*X)*(2-X))
    expr=[3*a/(5*(2*X-1)*q),3*X*b/(5*(X-2)*q),3*X*(X+1)*c/(5*(X-2)*(2*X-1)*q)]
    assert [ph(z)-Y for z in vals]==expr
else:
    import flint as F
    X=F.fmpz_poly([0,1]); q=X*X-4*X+1
    a=5*X**3-6*X*X+4*X-1;b=X**3-4*X*X+6*X-5;c=X*X-3*X+1
    vals=[(F.fmpz_poly([1]),F.fmpz_poly([1])),(X,F.fmpz_poly([1])),(-X*(X+1),q)]
    den=5*(1-2*X)*(2-X)
    expr=[(3*a,5*(2*X-1)*q),(3*X*b,5*(X-2)*q),(3*X*(X+1)*c,5*(X-2)*(2*X-1)*q)]
    for (n,d),(N,D) in zip(vals,expr):
        actual=(6*(1-X)**2*n-X*(X+1)*d)*q+X*(X+1)*den*d
        assert actual*D==N*den*d*q
assert (-12)**2-4*15*4<0 and (-8)**2-4*3*6<0
P=[(-1,4,-6,5),(-5,6,-4,1),(1,-3,1)]
def ev(p,x):
    s=0
    for c in reversed(p):s=s*x+c
    return s
def isolate(p,l,r):
    l,r=Q(l),Q(r)
    assert ev(p,l)*ev(p,r)<0
    es=ev(p,l)
    for _ in range(470):
        m=(l+r)/2;em=ev(p,m)
        assert em
        if em*es>0: l=m;es=em
        else:r=m
    assert ev(p,l)*ev(p,r)<0 and r-l<Q(1,10**135)
    return (l+r)/2
centers=[(m,isolate(P[m],l,r)) for m,l,r in [(0,0,1),(1,2,3),(2,0,1),(2,2,3)]]
argv=sys.argv[:]
sys.path.insert(0,str(parent));sys.argv=[str(parent/"gate.py"),mode]
try:
    with contextlib.redirect_stdout(io.StringIO()) as log:
        data=runpy.run_path(str(parent/"gate.py"))
finally:
    sys.argv=argv;sys.path.pop(0)
assert "All 21856 reflected interval comparisons separated" in log.getvalue()
sets,sep,center,val,groups,ra,at,D,nonzero=[data[k] for k in
    ("all_sets","sep","center","val","groups","ra","at","D","nonzero")]
bound=Q(1,25000) if direct else val(Q(1,25000))
n=0
for k,(m,z) in enumerate(centers,1):
    x=center(str(z),"1e-135");q=x*x-4*x+1
    assert all(nonzero(w) for w in (x,x-1,x-2,x+1,2*x-1,q))
    y=-x*(x+1)/q
    z=[val(1),x,y]
    V=[val(1),x**3*(x-2)/(1-2*x),x**3*(x-2)*(x+1)**2*(5*x*x-14*x+5)/q**4]
    assert all(nonzero(a) for a in z+V) and all(nonzero(a-b) for j,a in enumerate(z) for b in z[:j])
    t=1/z[m];i,l=[j for j in range(3) if j!=m]
    for j,g in enumerate(groups):
        a=center(g["a"],ra)
        assert nonzero(t*z[i]-a) and nonzero(t*z[l]-a)
        f=[at(D[k+1:],a) for k in range(6)]
        Hs,Ht=at(f,t*z[i])/V[i],at(f,t*z[l])/V[l]
        assert nonzero(Ht-Hs)
        pole=t*(z[i]*Ht-z[l]*Hs)/(Ht-Hs)
        S=[1-v for v in sets[5-j]]
        assert all(sep(pole,w)>bound for w in S)
        n+=len(S)
    print(f"Checked root {k}, initial unit position {m+1}: all six absolute forward poles separated by >1/25000.")
assert n==1472
print("Exact three normalized prefactors, all four real fibres and all 1472 reflected comparisons covered.")
