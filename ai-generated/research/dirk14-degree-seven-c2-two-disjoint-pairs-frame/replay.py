"""Original causal arithmetic for two disjoint repeat pairs."""
from pathlib import Path
from hashlib import sha256
from sympy import Poly, Rational as Q, cancel, expand, symbols

root = Path(__file__).resolve().parents[1]
single = root / "dirk14-degree-seven-c2-two-anchor-single-overlap-cap" / "README.md"
assert sha256(single.read_bytes()).hexdigest() == "ab97d7deae1170e833f68dfb37f226d2ce36d8b85b0e0f35c98bd9c2fb5dd8c2"
u,r,q,x,w,d = symbols("u r q x w d")
def J(p,y):
    return sum(a*y**(i+1)/(i+1) for (i,),a in Poly(p,u).terms())

assert expand(w*(r*d-r*r/2)-r*w*(d-r)-w*r*r/2) == 0
assert expand(J((u-r)*(u-q),r)-r*r*(3*q-r)/6) == 0
assert expand(J((u-r)*(u-x),r)-r*r*(3*x-r)/6) == 0
assert expand(J((u-r)*(u-x),x)-x*x*(3*r-x)/6) == 0
dims = [(m, 8-(m-5)) for m in (9,10,11)]
assert dims == [(9,4),(10,3),(11,2)]
assert [13-j for j in range(6)] == [13,12,11,10,9,8]
assert [10-j-1 for j in range(2)] == [9,8]
print("Original head and chronological two-node taps; two-vertical and six-site cofactor grade budgets: exact.")

p = (u-r)*(u-q)*(u-x)
tq = J((u-r)*(u-x),x)/((q-r)*(q-x))
ratio = -J(u*(u-r)*(u-q),r)/(r*r/(2*(r-q)))
assert cancel(ratio.subs(q,r/3)-r**3/27) == 0
err = (-J(p,x)-ratio*tq).subs({q:1,r:3})
assert cancel(err-x*x*(x-3)**3/(12*(x-1))) == 0
assert expand(J(p,r)*x*x*(3*r-x)-J(p,x)*r*r*(3*x-r)-r*r*x*x*(x-r)**3/4) == 0
assert expand((r-3*q)+3*(q-3*r)+8*r) == 0
assert expand((x-3*q)+3*(q-3*x)+8*x) == 0
print("Both genuine pooled D3/cofactor comparisons and pure-axis reciprocal-clock tests: exact.")
