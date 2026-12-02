#!/usr/bin/env python3
"""Exact literal scalar/mark arithmetic for all H supports in the two-share/one-pair chart."""
from hashlib import sha256
from pathlib import Path
import runpy
from sympy import Poly, Rational as Q, cancel, symbols

base = Path(__file__).resolve().parents[1]
for leaf, digest in (
    ("dirk14-diffuse-fifth-many-off-cap", "14da05195a2f457fca5a28b715cd739e879f3c6e22fb9b390041ec1946817a58"),
    ("dirk14-fifth-two-canceled-shares-full-H-timing-cap", "d7ad46194266dd5c6c454a85c16521ac3c2836ad5a275744e454e30cfee2dabc"),
):
    pin = base / leaf / "SHA256SUMS"
    blob = pin.read_bytes()
    assert sha256(blob).hexdigest() == digest
    for line in blob.decode().splitlines():
        h, name = line.split(maxsplit=1)
        assert sha256((pin.parent / name).read_bytes()).hexdigest() == h

x,y,z,p,d,u = symbols("x y z p d u")
I = lambda expression, at: Poly(expression, x).integrate().eval(at)

# Square and scalar height at the first proper row. The strict sign is
# independent of z and the orientation of the interval between 0 and y.
assert cancel(I(x*(x-y)*(x-z)**2,y) + y**3*(3*y*y-10*y*z+10*z*z)/60) == 0
assert cancel(3*y*y-10*y*z+10*z*z - (y*y/2 + 10*(z-y/2)**2)) == 0
assert cancel(p*p*p/2-I(x*x,p)-p**3/6) == 0
assert cancel(I(x*(x-d)/(p*(p-d)),d)-d**3/(6*p*(d-p))) == 0
print("Exact signed three-label P4 obstruction and nonzero first flat marked output.")

# The two degree-four hull moments when the support is 0,d,1,u.
F = x*(x-d)*(x-1)*(x-u)
C = 3*u*u-5*(d+1)*u+10*d
D = 3-5*(d+u)+10*d*u
assert cancel(I(F,u)+u**3*C/60) == 0
assert cancel(I(F,1)+D/60) == 0
assert C.subs(u,2) == 2
sol = u*(5-3*u)/(5*(2-u))
assert cancel(C.subs(d,sol)) == 0
assert cancel(D.subs(d,sol)-6*(u-1)**3/(u-2)) == 0
print("Exact two four-label scalar hull moments: disjoint roots after the undivided polar.")

# The inherited actual two-share determinant and late rank-one retap.
runpy.run_path(str(base / "dirk14-fifth-two-canceled-shares-full-H-timing-cap" / "replay.py"))
print("All nonempty numerical H supports and physical return timings dispatched in the written proof.")
