"""Check both fixed-node incidences, including all three real critical roots."""
from runpy import run_path
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations
root=Path(__file__).resolve().parent.parent
with redirect_stdout(StringIO()):
    c=run_path(str(root/"erk12-nineteen-late-surplus-four-three-real-inlet-census"/"check.py"))
fixed,I,box,F,val,isolate=[c[n] for n in ("fixed","I","box","F","val","isolate")]
ng=nt=0
for ids in combinations(range(5),2):
    rs=[r for i,r in enumerate(fixed) if i not in ids];a,b,z=rs
    p2=-a-b-z;p1=a*b+a*z+b*z;p0=-a*b*z
    pi=lambda y:val((box(1),p2,p1,p0),y)
    crit=lambda y:val((box(5),4*p2,3*p1,2*p0),y)
    ends=[F(0)]+[q.mid() for q in rs]
    halves=[isolate(crit,l,r,120)/2 for l,r in zip(ends,ends[1:])]
    for f in ids:
        alpha=fixed[f]
        assert (4*pi((1+alpha)/2)+pi(alpha)).sign() in (-1,1);ng+=1
        for t in halves:
            assert (4*t-1-alpha).sign() in (-1,1);nt+=1
assert (ng,nt)==(20,60)
print("all 20 labeled fixed choices: the scored forward 3,4 amplitude identity fails")
print("all 60 labeled critical half choices: forward 3 cannot equal the double at 2c3=1-alpha")
print("a regular double now forces coincidence of the two backward invariant clocks")
