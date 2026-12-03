from math import prod
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from runpy import run_path
from flint import arb,ctx
ctx.dps=80
O,Z=arb(1),arb(0)
def B(x):
    z=Q(x)
    return arb(z.numerator)/z.denominator
def box(lo,hi):
    lo,hi=Q(lo),Q(hi)
    return B((lo+hi)/2)+arb(0,B((hi-lo)/2).upper())
def nz(x):
    assert 0 not in x,x
    return x
def ev(P,x):return sum((a*x**j for j,a in enumerate(P)),start=Z)
def J(P,x):return sum((a*x**(j+1)/(j+1)for j,a in enumerate(P)),start=Z)
def hull(X):
    p=[O]
    for z in X:p=[b-z*a for a,b in zip(p+[Z],[Z]+p)]
    return p
def interp(X,F,y):
    return sum((f*prod((y-z)/nz(x-z)for j,z in enumerate(X)if i!=j)
               for i,(x,f) in enumerate(zip(X,F,strict=True))),start=Z)

# Rebuild the actual fifth, not just its rounded output.
P5=Path(__file__).resolve().parents[1]/"dirk14-degree-seven-cauchy-moving-jacobi-fifth"/"replay.py"
assert sha256(P5.read_bytes()).hexdigest()=="a3eb93fbf258b936403165997651571771e5e00eff9d397827d3544baf9186cf"
buf=StringIO()
with redirect_stdout(buf):
    raw=run_path(str(P5))
assert buf.getvalue()==P5.with_name("expected.txt").read_text()
E=raw["E"]
C=raw["C3"]
T=[raw[key]for key in ("xj","zj","tj")]
x,z,t=T
F=[Z]+C
a,b=[J(F,v)/nz(ev(F,v))for v in T[:2]]
m=(b-a)/nz(z-x)
l=a-m*x
P=[d-l*c-m*e for d,c,e in zip([Z]+[a/(i+2)for i,a in enumerate(C)],
                              C+[Z],[Z]+C,strict=True)]
assert box(".85",".86").contains(nz(P[4]))
v=-P[3]/P[4]-sum(T,start=Z)
assert box(".11446386555",".11446386556").contains(v)
assert all(abs(v-y).lower()>B(".08")for y in T+E)
nz(ev(F,v))
R=[Z]+hull(T+[v])
for label,word,lo,hi in (
    ("D5",R,".07388000865",".07388000867"),
    ("M(XG)",[Z]+F,"-.18070867489","-.18070867487"),
):
    vv=[J(word,z)/nz(ev(F,z))for z in T+[v]]
    residual=vv[3]-interp(T,vv[:3],v)
    assert box(lo,hi).contains(residual)
    nz(residual)
    print(f"Original {label} necessary sixth-row difference is strictly nonzero.")
print("All putative filler choices share the same unique separated sixth clock.")
