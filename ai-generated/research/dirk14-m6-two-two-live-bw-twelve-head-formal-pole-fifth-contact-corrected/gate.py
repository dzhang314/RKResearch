#!/usr/bin/env python3
"""Check exact next-exterior nonidentity and the forced-repeat obstruction."""
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from pathlib import Path
import contextlib,io,os,runpy,sys
assert sys.argv[1:] in (["fast"],["direct"])
mode=sys.argv[1]; direct=mode=="direct"
here=Path(__file__).resolve().parent
name="dirk14-m6-two-two-live-bw-twelve-head-formal-pole-fourth-amplitude-corrected"
table=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
roots=os.environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(os.pathsep)
folder=next(Path(r)/name for r in roots if (Path(r)/name/"SHA256SUMS").is_file()
    and sha256((Path(r)/name/"SHA256SUMS").read_bytes()).hexdigest()==table[name])
orig=sys.argv[:]
sys.path.insert(0,str(folder))
sys.argv=[str(folder/"gate.py"),mode]
try:
    with contextlib.redirect_stdout(io.StringIO()):
        G=runpy.run_path(str(folder/"gate.py"))
finally:
    sys.argv=orig
    sys.path.pop(0)
at,center,nz,D,scales,sign,val=map(G.__getitem__,('at','center','nz','D','scales','sign','val'))
if direct:
    from rational_intervals import I
    P=1<<512
    def islo(v):
        k=isqrt((v.numerator*P*P)//v.denominator)
        assert F(k*k,P*P)<=v<F((k+1)**2,P*P)
        return k
    def sqrt_bound(v):
        assert v.a>0
        return I(F(islo(v.a),P),F(islo(v.b)+1,P))
    def distance(v):return v.absmin()
else:
    def sqrt_bound(v):
        assert v>0
        return v.sqrt()
    def distance(v):return v.abs_lower()
gap=F(1,10**20) if direct else val(F(1,10**20))

def test(a,x,t):
    q=x*x-4*x+1
    assert nz(q) and nz(t) and nz(2*x-1) and nz(x-2)
    y=-x*(x+1)/q; s=a/t
    def p3(z):return z*(z-1)*(z-x)
    def I3(z):return z**4/4-(1+x)*z**3/3+x*z*z/2
    def V(z):return (z*z*(3*x-(1+x)*z)+3*y*p3(z))/(2*x-1)
    def IV(z):return (z**3*(x-(1+x)*z/4)+3*y*I3(z))/(2*x-1)
    def P4(z):return z*(z-1)*(z-x)*(z-y)
    def I4(z,k=0):
        return z**(5+k)/(5+k)-(1+x+y)*z**(4+k)/(4+k)+(x+y+x*y)*z**(3+k)/(3+k)-x*y*z**(2+k)/(2+k)
    def I5(z,k=0):return I4(z,k+1)-s*I4(z,k)
    def E(z):return (1-2*x)/12*((6*(1-x)**2*z-x*(1+x))/(5*(1-2*x)*(2-x))-y)
    def D1(z):return -(2*q*z+x*(x+1))/(4*(x-2)*(2*x-1))-y/4
    assert nz(I5(s)) and nz(P4(s))
    c0=P4(s)*IV(s)-I4(s)*V(s)
    c1=I4(s)-E(s)*V(s)+P4(s)*D1(s)
    ep=E(s); disc=c1*c1-4*ep*c0
    sg=sign(disc)
    assert sg in (-1,1)
    if sg<0:return 0
    assert nz(ep)
    u=I5(s,1)/I5(s)
    old=(val(1),x,y)
    ratio=(val(1),x**3*(x-2)/(1-2*x),x**3*(x-2)*(x+1)**2*(5*x*x-14*x+5)/q**4)
    def psi(z):
        out=val(0)
        for i,k in enumerate(old):
            assert nz(ratio[i])
            v=-I5(k)/ratio[i]
            for j,m in enumerate(old):
                if i!=j:
                    assert nz(k-m)
                    v*= (z-m)/(k-m)
            out+=v
        return out
    assert nz(psi(val(0))) and all(nz(u-z) for z in (*old,s,val(0)))
    fi=[at(D["D"][i+1:],a) for i in range(6)]
    fu,ft=at(fi,t*u),at(fi,t)
    assert nz(ft) and nz(fu) and nz(t-a) and nz(t*u-a)
    Hu=fu*(t-a)/(ft*(t*u-a))
    diag=(I5(u)+psi(u)*Hu)/(P4(u)*(u-s))
    sd=sqrt_bound(disc)
    for k in (-1,1):
        r=(-c1+k*sd)/(2*ep)
        al=(r-V(s))/P4(s)
        W=V(u)+al*P4(u)
        IW=IV(u)+al*I4(u)
        value=IW+(D1(u)+al*E(u))*Hu+diag*(Hu-W)
        assert distance(value)>gap
    return 2

out=[]
for group in G["groups"]:
    a=center(group["a"],G["ra"])
    n=0
    for box in group["boxes"]:
        ex,ei=box["x"]
        if F(ei):continue
        x=center(ex,G["rx"])
        F2=scales(D,a,x,at,D["b2"],D["c2"],val(0))
        ts=[center(t,G["rt"]) for t,v in box["t"] if not F(v)]
        choices=[t for t in ts if not nz(at(F2,t))]
        assert len(choices)==1
        n+=test(a,x,choices[0])
    out.append(n)
    print(f"Embedding {len(out)}: {n} necessary clock–amplitude intervals pass nonzero primitive, zero-window, and forced-fifth denominator checks; actual residual separated from zero by >1e-20.",flush=True)
assert out==[32,16,24,16,20,24]
print("All 132 real intervals checked. The true fifth exterior eliminant is nonzero after the old double factors; prospective degree at most six, and the early changed repeat fails.")
