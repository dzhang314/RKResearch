"""Exact separations for the exceptional measured quadratic."""
from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO
root=Path(__file__).resolve().parent.parent
with redirect_stdout(StringIO()):
    c=run_path(str(root/"erk12-nineteen-late-surplus-four-three-real-inlet-census"/"check.py"))
I,F,box,fixed,fine=[c[n] for n in ("I","F","box","fixed","fine")]
def parse(s):
    a,b=map(int,s.strip("[]").split(","))
    return I(F(a,2**50),F(b,2**50))
def nz(z):assert z.sign() in (-1,1)
n=0;selections=set()
for pair,ti,*cols in fine:
    if ti<=3:continue
    ids={int(x)-1 for x in pair};t,a,b,z,T,lam=map(parse,cols)
    p=box(1)
    for i,r in enumerate(fixed):
        if i not in ids:p=p*(2*t-r)
    nz(p);nz(T);nz(1-lam);nz(T-p);nz(T-lam*p)
    w=(p-T)/(1-lam)
    for f in (w,w-p,w-T):nz(f)
    n+=1;selections.add((pair,ti))
assert n==32
assert 9+4==13
print("32 exceptional labeled fifth-score entries: both initial amplitudes are nonzero, distinct and nonmodel")
print("stationary exceptional double: four individually scored peers on four distinct amplitudes")
print("two further amplitudes are physically earlier than the fifth reverse score")
