"""Strict outward signs of the two true old top-correction moments."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path

root = Path(__file__).resolve().parent.parent
with redirect_stdout(StringIO()):
    old = run_path(str(root/"dirk14-degree-six-disjoint-origin-jacobi-old-root/replay.py"))
Q,O=old["Q"],old["O"]
a=old["scale"]
b=old["sites"]
delta=[a**7/2688,O,a**7*old["delta_r"],O,O]
assert len(b)==5 and all(0 not in x-y for i,x in enumerate(b) for y in b[:i])
assert all(0 not in delta[i] for i in (0,2))
mark=old["inter"](b,delta)
assert len(mark)==5
for x,d in zip(b,delta):
    assert 0 in old["ev"](mark,x)-d
def integral_product(p,q):
    return sum((a*b/(i+j+1) for i,a in enumerate(p) for j,b in enumerate(q)),O)
v1,v2=[integral_product(mark,p) for p in old["basis"]]
assert Q("1.43e-7")<v1<Q("1.44e-7")
assert Q("3.67e-7")<v2<Q("3.69e-7")
print("True old I interpolates the scaled physical top defects: live at 1−a and 1−ar, zero at the three literal primitive copies.")
print("Strict outward: 1.43e−7 < integral I p1 < 1.44e−7; 3.67e−7 < integral I p2 < 3.69e−7.")
