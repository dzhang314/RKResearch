"""Exact tap and degree identities for the one-disjoint-repeat frame."""
from pathlib import Path
from hashlib import sha256
from sympy import Rational as Q, cancel, symbols

here = Path(__file__).resolve().parent
sources = {
    "dirk14-degree-seven-c2-two-anchor-single-overlap-cap":
        "ab97d7deae1170e833f68dfb37f226d2ce36d8b85b0e0f35c98bd9c2fb5dd8c2",
    "dirk14-eight-old-diffuse-d2-separated-five-cap":
        "ad26b4c8fbba8134000fd88a7e3ad1ff82bcc955c6c3a9c1ea11e1daadcced96",
}
for leaf, digest in sources.items():
    assert sha256((here.parent / leaf / "README.md").read_bytes()).hexdigest() == digest

s, t, delta, delta_b, a, b = symbols("s t delta delta_b a b", nonzero=True)
J1, Jt = t, t*t/2
C = t*t/(2*(t-s))
assert cancel(C+t-C-J1) == 0
assert cancel(s*C+t*(t-C)-Jt) == 0
assert cancel((a*s*delta-a*s*s/2)-s*(a*delta-a*s)-a*s*s/2) == 0
assert cancel(sum(q*(s*rowtotal-s*s/2-s*(rowtotal-s))
                  for q,rowtotal in ((a,delta),(b,delta_b)))-(a+b)*s*s/2) == 0
H1 = C.subs(t,1)
mu = (1-s)*(1-3*s)/3
assert cancel(H1*s*s+(1-H1)-Q(1,3)-H1*mu) == 0
print("Original first-off primitive taps, head-local residual and pair-pool adjacency identity: exact.")

w, h, K, ps, p0, p1, z, H, mark = symbols("w h K ps p0 p1 z H mark")
r = a/b
m = 1+r
g = H/m
V = (w+r*delta)/m
bb = V-g
assert cancel((w-bb)-r*bb-(H-r*delta)) == 0
off_b = (w-h)/m
assert cancel((w-off_b)-r*off_b-h) == 0
assert cancel((w-h)*g-off_b*H) == 0
xi = (1-s)*p0+s*p1-ps
# z denotes sum of preceding off tap times that donor's scalar input.
orig = w*ps+z
aux = bb*ps+z/m+g*((1-s)*p0+s*p1)
assert cancel(aux-(orig+r*delta*ps)/m-g*xi) == 0
assert cancel((orig+r*delta*ps)/m-((w+r*delta)*ps+z)/m) == 0
assert cancel((V-g)*g+mark/m+s*g*H1-(bb*H+mark)/m-s*g*H1) == 0
assert cancel(((1-s)*h*p0+s*h*p1+(w-h)*ps)-w*ps-h*xi) == 0
assert cancel((w-h)*g+mark+s*h*H1-(off_b*H+mark+s*h*H1)) == 0
print("Auxiliary nonzero-pool redistribution preserves the original scalar and marked tap formulas.")

assert (1-s)+s-1 == 0
assert s-s == 0
assert cancel(mu+s-s*s-(1-s)/3) == 0
assert cancel(H1*(1-s)/3-Q(1,6)) == 0
assert cancel(g-H*b/(a+b)) == 0
assert all(10+d <= 13 for d in (1,2,3))
assert (11-2)-6 == 3 and 8-3 == 5
assert [(13-j, j-2) for j in range(2,6)] == [(11,0),(10,1),(9,2),(8,3)]
assert [(11-j,10-j) for j in range(3)] == [(11,10),(10,9),(9,8)]
print("Zero auxiliary origin, true cubic-height rescaling and original degree-thirteen monomial-square budget: exact.")
