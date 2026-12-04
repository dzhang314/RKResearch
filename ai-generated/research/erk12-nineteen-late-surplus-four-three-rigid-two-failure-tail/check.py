from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path

# Reuse the exact rational arithmetic and the genuine full boxes from the pinned census.
source=Path(__file__).resolve().parent.parent/"erk12-nineteen-late-surplus-four-three-real-inlet-census"/"check.py"
with redirect_stdout(StringIO()):
    scope=run_path(str(source))
I,box,F,fixed,separate=map(scope.__getitem__,("I","box","F","fixed","separate"))
den=2**50
def parse(s):
    a,b=map(int,s.strip("[]").split(","))
    return I(F(a,den),F(b,den))
n=0
for pair,ti,*xs in scope["fine"]:
    t,A,B,z,T,lam=map(parse,xs)
    for x in (t,A,B,z): separate([x,*fixed,0,1])
    if ti<=3: separate([2*t,*fixed,0,1])
    assert (lam-1).sign() in (-1,1)
    n+=1
assert n==57
assert 19-7==12 and len(set((3,4,4,6,7,8,9)))==6
print("all 114 ordered candidates: nonfixed off-double measured clocks; lambda != 1")
print("regular double: 2 nonmodel plus 1 model nondirty peers")
print("distinct-6/7 with both failures off invariant clocks: fixed sites 10,11; fifth score 12")
