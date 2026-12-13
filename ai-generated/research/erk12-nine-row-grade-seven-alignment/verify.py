"""Exact rank and identity audit, using the pinned first-departure verifier."""
from contextlib import redirect_stdout
from functools import lru_cache
from hashlib import sha256
from io import StringIO
from pathlib import Path
from runpy import run_path
import sys
import sympy as s

if not __debug__:
    raise RuntimeError("Assertions are required")
if len(sys.argv) != 2:
    raise SystemExit("usage: python3 verify.py /path/to/first-departure/verify.py")
source=Path(sys.argv[1])
assert sha256(source.read_bytes()).hexdigest()==(
    "092571250ab742fd49d158cebaffd89e69beb6fc1dfaff92190da9b8a1801e4f"
)
with redirect_stdout(StringIO()):
    p=run_path(str(source))
head,extended=p["head"],p["extended"]
x,D,E,Z,W=(p[k] for k in ("x","D","E","Z","W"))
q=s.Rational
x0,env0=p["x0"],p["env0"]
N0=(x-q(1,3))*(x-q(1,2))*(x-q(2,3))*(x-1)
Ns=(x-q(1,3))*(x-q(1,2))*(x-q(2,3))*(x-x0)
P=p["P"]
identity_w=(x-q(1,2))*(W+(81*x**2-85*x+20)*E/18)+D/729+67*(Z-x*E/2+D/27)/90
identity_ez=q(90500,273)*Ns*E-(x*P/2+3*x)*E+E*Z+6*Z+485*D/2187
for env in p["eval_list"](head)+[env0]:
    assert identity_w.subs(env)==identity_ez.subs(env)==0
assert (N0*E).subs(env0)!=0
assert all((N0*E).subs(env)==0 for env in p["eval_list"](head))
_,_,X,d,e,_,_=p["stage_data"](head)
V8=s.Matrix.hstack(*p["chosen"](head),head*X**3*e)
assert V8[1:,:].det()==q(1,124937789194027008)
assert extended[9,9]==0
assert p["eval_list"](extended)[9]==env0
print("Eight-row minor and nonzero clock-product pivot verified")
print("Both grade-seven identities hold on the literal head and forced departure profile")

# Expand all rooted trees directly on both physical prefixes, not a moment slice.
trees=p["trees"]+list(p["multiset"](7))
size,factorial=p["size"],p["factorial"]
assert [sum(size(t)==i for t in trees) for i in range(1,9)]==[1,1,2,4,9,20,48,115]
for A,expected in ((head,(7,8)),(extended,(7,9))):
    one,c,C,*_=p["stage_data"](A)
    @lru_cache(None)
    def phi(t):
        v=one
        for child in t:
            v=v.multiply_elementwise(A*phi(child))
        return v
    def pure(t):
        return phi(t)-q(size(t),factorial(t))*C**(size(t)-1)*one
    assert tuple(s.Matrix.hstack(*(pure(t) for t in trees if size(t)<=n)).rank()
                 for n in (7,8))==expected
    print(A.rows,"physical rows:",len(trees),"rooted trees, pure ranks",expected)

# Off normalized time 1, away from d's support, the dirty label specializes
# the second identity to a single polynomial times the nonzero e.
assert s.expand(identity_ez.subs({D:0,Z:x*E/2}).subs(E,P)-q(90500,273)*Ns*P)==0
U=p["H"]-q(9,2)*p["V"]
for t in (q(1,3),q(1,2),q(2,3),x0):
    assert U.subs(E,P).subs(x,t)==0
assert U.subs(x,1)==0
assert U.subs({x:q(1,3),E:-q(1,81)})==0
assert s.expand(U.subs(E,0)+q(9,4)*x**2*(x-1)**2*(2*x-1))==0
assert s.expand(identity_w.subs({D:0,E:0,Z:0})-(x-q(1,2))*W)==0
TU=p["TH"]-q(9,2)*p["TV"]
assert s.expand(TU.subs({D:0,E:0,Z:0})+q(3,4)*x**3*(x-1)**3-q(81,4)*W)==0
print("Dirty labels cannot give a second profile; clean causal condition is incompatible")
