#!/usr/bin/env python3
"""Full H228 residue-unit check for the original shared affine marker."""
from hashlib import sha256
from pathlib import Path
import sys

here = Path(__file__).resolve().parent if "__file__" in globals() and __file__ != "<stdin>" else Path(sys.argv[1]).resolve()
prior = here.parent / "erk12-nineteen-protected-two-five-three-layer-zero3-first5-H228-clean11" / "replay.py"
raw = prior.read_bytes()
assert sha256(raw).hexdigest() == "682f5203a3c04445e7eac5c6e5c88a0c620afe2f37c1072e1d750b4211447a5f"
src = raw.decode()
cut = "wp=c(s.Rational(1,120))"
assert src.count(cut) == 1
# The original projection and full-algebra triangular recovery only.
env = {"__name__": "__main__", "__file__": str(prior)}
exec(compile(src.split(cut)[0], str(prior), "exec"), env)
a, rr, tt, c, prod = (env[k] for k in ("a", "rr", "tt", "c", "prod"))
assert a.p == 181 and a.m.degree() == 228

def d5(x):
    return (132*x**5 - 330*x**4 + 300*x**3 - 120*x**2 + 20*x - 1) % a.m

theta = prod(rr**3 % a.m, (6*rr*rr - 15*rr + 10) % a.m)
E = d5(tt)
den = prod(rr-1, theta)
m = prod(prod(rr, d5(prod(tt, rr))) - prod(theta, E), a.inv(den))
z = -prod(tt, E-m) % a.m
coeffs = (-1, 20, -120, 300, -330, 132)
value = sum((prod(c(d), z**(i+1) % a.m, m**(5-i) % a.m)
             for i, d in enumerate(coeffs)), a.zero) % a.m
assert value.gcd(a.m) == a.one
print("actual H228 shared-marker norm: gcd 1 in the full degree-228 residue algebra at 181")
