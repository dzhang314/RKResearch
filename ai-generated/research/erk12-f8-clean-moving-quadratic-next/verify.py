"""Check the exact first-reader normalization and physical collision-free next gate."""
from fractions import Fraction
from functools import reduce
from hashlib import sha256
from math import prod
from pathlib import Path
import os
import sys

from flint import arb, arb_poly, fmpq, fmpq_poly

base = Path(os.environ.get("RK_FIRST_T_PACKET", str(Path(__file__).resolve().parent.parent / "erk12-f8-clean-moving-first-t-root")))
pins = {
    "kernel.py": "8ab4a3c55f34422d45a49fef4d4ce074dc153470a13ca503ca6c92250fc42441",
    "verify.py": "dbcec440eb05d8b57b7a3d731bf6b823467895d210fcc28a8a60125e2d6ff5ff",
    "physical.py": "52df19652d1df04bdb07ce8251e0d656418964c5743700e4ae27ed4f1b65b808",
}
for name, digest in pins.items():
    assert sha256((base / name).read_bytes()).hexdigest() == digest
sys.path.insert(0, str(base))
from kernel import run3


def core(T, K, di, Pi, s, u, cf):
    """Two independent permanent primitive polynomials and the degree-two eliminant."""
    y = T([0, 1])
    v = [K(1), s, u]
    shape = [reduce(lambda p, a: p * a, ((y - z) * (K(1) / (x - z)) for j, z in enumerate(v) if i != j), T([1]))
             for i, x in enumerate(v)]
    z = y * (y - 1) * (y - s) * (y - u)
    ph = [(di[0] + K(1, 6)) * p - (Pi[0] - K(1, 4)) * d for p, d in zip(Pi, di)]
    h = y * sum((T([q / x]) * L for q, x, L in zip(ph, v, shape)), T())
    Pz, Ph = z.integral(), h.integral()
    Rz = sum((L * Pz(x) * g for L, x, g in zip(shape, v, cf)), T())
    Rh = sum((L * Ph(x) * g for L, x, g in zip(shape, v, cf)), T())
    Eliminand = Rh * Pz - Rz * Ph
    factor = y**2 * (y - 1) * (y - s) * (y - u)
    return z, h, Pz, Ph, Rz, Rh, Eliminand, factor


def q(a, b=1):
    v = Fraction(a) / Fraction(b)
    return fmpq(v.numerator, v.denominator)


th = []
for t_phys in [q(1, 7), q(2, 5), q(5, 7), q(7, 6)]:
    u, e = q(2, 3), -q(15795, 64)
    res, Q4, A, di, Pi, geom, cf, *_ = run3([u, e, t_phys], q, True)
    tau, t, *_ = geom
    _, _, Pz, Ph, Rz, Rh, E, factor = core(fmpq_poly, q, di, Pi, q(1, 2), u, cf[:3])
    assert res[1] == Rz(t) - cf[3] * Pz(t)
    assert res[2] == Rh(t) - cf[3] * Ph(t)
    dst, rem = divmod(E, factor)
    assert not rem and dst.degree() == 2 and dst[2] != 0
    th.append(dst / dst[2])
assert len(set(str(i) for i in th)) == 1
print("four independent rational row reconstructions: exact primitive differences, fixed monic quadratic and all five counted collision factors")

# Import the actual published isolated first-t root and old guarded rows only after checking source pins.
from physical import A, R, box, cf, di, o, s, shape, u, z
from verify import aQ

_, h, Pz, Ph, Rz, Rh, E, factor = core(arb_poly, aQ, di, Pi := run3(box, aQ, True)[4], s, u, cf[:3])
tau, t, g, k, beta, Ts, Tu = shape
p1, p2 = aQ(1, 4), -aQ(1, 6)
dp, ds, du = di
Pp, Ps, Pu = Pi
assert 0 not in Pz(t)
Dt = dp * cf[0] * (tau - t) / (cf[3] * (tau - 1))
Pt = (Pp * cf[0] * (s - t) + Ps * cf[1] * (t - 1)) / (cf[3] * (s - 1))
ph_t = (dp - p2) * Pt - (Pp - p1) * Dt
Y = arb_poly([0, 1])
Z = Y * (Y - 1) * (Y - s) * (Y - u)
assert 0 not in Z(t)
xi = (h(t) - ph_t) / Z(t)
P = (h - Z * xi).integral()
phys = arb_poly([P[i] * tau**i for i in range(len(P))])
ys = A[:4]
sgn = []
for k, v in enumerate(R):
    nodes = A + [w for j, w in enumerate(R) if j != k]
    g_v = arb_poly.from_roots(nodes).integral()(o)
    assert 0 not in g_v
    L5 = arb_poly.from_roots([A[4], A[5]] + [w for j, w in enumerate(R) if j != k])
    actual = (phys * L5).integral()(o)
    rpoly = Rh - Rz * xi
    bind = (g_v * phys(v) - rpoly(v * tau) / 70) / prod(v - y for y in ys)
    assert 0 in actual - bind
    assert 0 not in actual
    sgn.append(1 if actual > 0 else -1)
assert sgn == [-1, 1, -1, 1]
print("independent physical five-point divided-difference balance at the published exterior fibre", sgn)

def linquot(f, x):
    v = list(f.coeffs()[1:])
    for j in range(len(v) - 2, -1, -1):
        v[j] += x * v[j + 1]
    assert 0 in f[0] + x * v[0]
    return arb_poly(v)


quad = E
for a in (z, z, o, s, u):
    quad = linquot(quad, a)
assert quad.degree() == 2 and 0 not in quad[2]
other = -quad[1] / quad[2] - t
assert other > aQ("0.54") and other < aQ("0.55")
assert all(0 not in other - x for x in (z, o, s, u, t, tau))
from verify import D, dQ

alt = run3([D(u), D(box[1]), D(other / tau)], dQ, True)
assert alt[0][1].x > aQ("1.83e-7")
assert alt[0][2].x < -aQ("6.33e-9")
print("at the same exact early geometry the other quadratic root has both original first-t residuals strictly nonzero")
