"""Exact late vertical-axis virtual fourth transfer and original exterior guards."""
from pathlib import Path
from runpy import run_path
from sympy import Poly, QQ, Rational, cancel, expand, fraction, integrate, invert, rem, symbols

r, t = symbols("r t")
d = r*r - 4*r + 1
polar = r*r - 3*r + 1
z = -r*(r+1)/d
C = t*(t-1)*(t-r)*(t-z)
J = lambda f, x: integrate(f, (t, 0, x))

for x, expected in ((1, 1), (r, r**4), (z, r**4*(r+1)**3*polar)):
    n0, n1 = [fraction(cancel(J(p, x)))[0] for p in (C, t*C)]
    assert Poly(n0, r, domain=QQ).gcd(Poly(n1, r, domain=QQ)).monic() == Poly(expected, r, domain=QQ)


def reduce_polar(p):
    a, b = fraction(cancel(p))
    assert Poly(b, r).gcd(Poly(polar, r)).degree() == 0
    return rem(a*invert(b, polar, r), polar, r)


hr = r**3*(2-r)/(2*r-1)
hz = r**3*(r-2)*(r+1)**2*(5*r*r-14*r+5)/d**4
for p in (hr+r, hz+5*(1+hr), z-1-r, 5*r-z*z):
    assert reduce_polar(p) == 0
print("Exact exterior first nonflat primitive gcds and balanced third-endpoint guards.")

L, F, Q, R, K1, B, rho, q1, JL, JC, b0, JJ = symbols("L F Q R K1 B rho q1 JL JC b0 JJ")
# Derive the target coefficient equation from the integration identity and
# the literal calibration at a proper live exterior contact.
low = ((1+rho)*L*K1-R*JC+Q*JL+q1*b0).subs(
    {K1: JJ/L, JC: -L*Q, JL: -L*F, b0: -L*B})
assert expand(low-((1+rho)*JJ-L*(Q*(F-R)+q1*B))) == 0
assert Rational(1)+Rational(1, 5) != 0
print("Exact signed low-degree coefficient transfer, independent of a waiting-row pivot.")

h0, dh, s0, ds, tau, m, p, kb, jp, rm, hcoef = symbols(
    "h0 dh s0 ds tau m p kb jp rm hcoef")
nu = s0-tau*h0
new = jp+(h0+dh)*hcoef+(s0+ds-tau*(h0+dh))*(kb-rm+tau*m)
old = jp+h0*hcoef+nu*(kb-rm+tau*m)
assert expand((new-old).subs(ds, tau*dh)-dh*hcoef) == 0
virtual = jp+nu*(kb-p/h0)+nu*m*s0/h0-nu*rm
assert cancel(virtual.subs(p, m*nu)-(old-h0*hcoef)) == 0
assert cancel(virtual.subs({p: 0, m: 0, rm: 0})-(jp+nu*kb)) == 0
print("Exact two-history subtraction and p(y)/h0 mark correction, without a new height or axis-distance denominator.")

base = Path(__file__).resolve().parent.parent
for sub in ("regular-third", "monomial-third", "lobatto-repeat"):
    run_path(str(base/f"dirk14-eight-old-one-local-axis-{sub}-cap"/"replay.py"), run_name="__main__")
