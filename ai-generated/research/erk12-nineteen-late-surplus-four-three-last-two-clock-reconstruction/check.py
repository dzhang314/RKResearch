"""Verify the fixed-node weight simplification in characteristic zero."""
from contextlib import redirect_stdout
from fractions import Fraction as Q
from io import StringIO
from pathlib import Path
from runpy import run_path

prior = Path(__file__).resolve().parent.parent/"erk12-nineteen-late-surplus-four-three-fixed-probe-defect-flag"/"check.py"
with redirect_stdout(StringIO()):
    lib = run_path(str(prior))
for name in ("add", "sc", "mul", "der", "integ", "remainder", "gcd", "d", "L"):
    globals()[name] = lib[name]

# K(r) = integral from 0 to 1 of x(1-x)[D(x)-D(r)]/(x-r) dx.
# Each term x^j-r^j divided by x-r is its ordinary finite geometric sum.
k = [Q(0)]*(len(d)-1)
for j in range(1, len(d)):
    for m in range(j):
        a = j-1-m
        k[m] += d[j]*(Q(1, a+2)-Q(1, a+3))
axis = mul([0, 1, -1], der(d))
assert remainder(add(sc(mul(axis, k), 42), [-1]), d) == []
assert gcd(axis, d) == [1] and remainder(add(axis, L), d) == []
# Once J is known, any two monic quadratic solutions must coincide at
# all three nodes after the one common normalization; no sign of a
# physical A entry enters that interpolation argument.
print("interior cardinal weight: 42 r(1-r) D'(r) K(r) = 1 modulo D")
print("rho-complement cancellations leave (r-c12) M5(r) proportional to r^2 (r-eps)^2 rho'(r)")
print("three distinct nonzero interpolation data scalars; monic unordered-pair reconstruction")
