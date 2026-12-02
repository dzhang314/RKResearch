"""Exact polynomial and physical primitive checks for the nonterminal fold theorem."""
import contextlib
import io
import os
import runpy
from hashlib import sha256
from pathlib import Path
from sympy import Matrix, QQ, factor, integrate, symbols
from sympy.polys.fields import field

root = Path(os.environ.get("RK_RESEARCH_DIR", Path(__file__).resolve().parent.parent))
pins = {
    "stage-minimal-full-frame": "6da9547bdc50e66c649c35f2050558298f15694b9c81a7bacde586124b03b113",
    "defect-label-pruning": "8bb23fbca32309417dab306aa87893071f7dc6c6c140ba4a7aba9f688757b675",
    "one-label-unequal": "8a4dabe458616d0597436f7fc4f979250dc6d7f8e9ea1c6329f12170188edf49",
    "one-label-complete": "d6b13185c5ba3692b323d029ab457b72edd0ba4237c565ce9027b40e5e2ebe88",
    "first-clean-chronology": "947e3b08d8264214aa8f3ef43f822a47974e0695d2ac25c8aca082180dc98307",
    "four-dirty-contact": "95a49f89bae03f49d0d8b09abb054f76fb49f3e74efded5da8bee69645172e8c",
    "first-clean-zero-clock": "6f0beb0baf6e48dd09a6ae2eb99379f4a85b2ec1747a6ae05e284724cd2d60d6",
}
for name, checksum in pins.items():
    d = root / ("erk-dense-five-" + name)
    raw = (d / "MANIFEST.sha256").read_bytes()
    assert sha256(raw).hexdigest() == checksum
    for line in raw.decode().splitlines():
        digest, path = line.split(maxsplit=1)
        assert sha256((d / path.strip()).read_bytes()).hexdigest() == digest

A, u, X = symbols("A u X")
assert factor(integrate(X*(X-1)*(X-2)*(X-u), (X, 0, u))) == -u**3*(3*u*u-15*u+20)/60

def contrast(rows, first, second):
    L = Matrix([r + [0]*(5-len(r)) for r in rows])
    c = L * Matrix([1]*5)
    d = L*c - c.applyfunc(lambda x: x*x/2)
    f = L*d
    assert c[first] == c[second] == 2
    assert factor(d[first] - d[second]) == 0
    return factor(f[second] - f[first])

normal = [[], [A], [1-1/(2*A), 1/(2*A)], [-2+2/A, -2/A, 4], [5-4/A, 4/A, -4, 1]]
rough = [[], [2], [QQ(3,4), QQ(1,4)], [-1,-1,4], [6,3,-8,1]]
assert contrast(normal, 3, 4) == -3*A
assert contrast(rough, 1, 4) == -6
assert 15**2-4*3*20 < 0 and 15**2-4*6*10 < 0
print("Both true one-label physical contrasts and the nonzero nodal primitive checked")

K,a,b,x = field("a b x",QQ)
o,z = K(1),K(0)
xy = runpy.run_path(str(root / "erk-dense-five-four-dirty-contact" / "build.py"))["xy"]
h = xy(a,K(2),None,b_fixed=b,prefix=True)
L,c,d,y = (h[k] for k in ("L", "c", "d", "y"))
dot = h["dt"]
assert h["Q"][0] and h["at"](h["Q"],o)
assert y == -2*a*b/(2*a*b-2*a-2*b+1)
assert d[4] == d[6] == 0
for i,p in enumerate(([o]*7,c,[v*v for v in c],[v**3 for v in c],d,[v*w for v,w in zip(c,d)])):
    expect = y**(i+1)/(i+1) if i < 4 else z
    assert dot(L[6],p) == expect
J = [dot(row,[v*v*w for v,w in zip(c,d)]) for row in L]
assert J[4] == -a*(2*b-1)/24
assert J[6] == J[4]*y**3*(6*y*y-15*y+10)
print("Regular four-dirty source: true six clean target reads and nonzero J(y)")

with contextlib.redirect_stdout(io.StringIO()):
    singular = runpy.run_path(str(root / "erk-dense-five-first-clean-zero-clock" / "verify.py"))
K,j = field("j",QQ)
o,z = K(1),K(0)
L,c,d,y,Q,_,_,_,_,_,_,J,_ = singular["make"](j,o)
_,_,_,_,_,at,_,dot,_,_ = singular["make_arithmetic"](o)
assert Q[0] and at(Q,o) and y == 2*j/(2*j+1) and d[4] == d[6] == 0
for i,p in enumerate(([o]*7,c,[v*v for v in c],[v**3 for v in c],d,[v*w for v,w in zip(c,d)])):
    expect = y**(i+1)/(i+1) if i < 4 else z
    assert dot(L[6],p) == expect
assert [dot(row, [v*v*w for v,w in zip(c,d)]) for row in L] == J
assert J[4] == o/48 and J[6] == J[4]*y**3*(6*y*y-15*y+10)
print("Dirty-zero four-dirty source: true six clean target reads and nonzero J(y)")
print("All one-, four-, and five-label alternatives to a truthful seventh row excluded")
