#!/usr/bin/env python3
"""Compare the small matrix deflation with the existing exact Hermite replay."""

from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import sys
from flint import fmpq
import sympy as s

SEAM = (
    Path(__file__).resolve().parent.parent
    / "strict-sdirk7-eight-real-fourth-seam" / "check-fourth-seam.py"
)

B = (
    (2100, 2100, 1540, 350, 420, 105),
    (2100, 1960, 1400, 280, 315, 70),
    (1540, 1400, 1010, 175, 190, 38),
    (350, 280, 175, 35, 35, 7),
    (420, 315, 190, 35, 33, 6),
    (105, 70, 38, 7, 6, 1),
)
G = (
    (6300, 12600, 1260, 105),
    (12600, 24480, 2340, 180),
    (1260, 2340, 210, 15),
    (105, 180, 15, 1),
)


def bilinear(matrix, x, y):
    return sum(a * x[i] * y[j]
               for i, row in enumerate(matrix) for j, a in enumerate(row))


def exact_parent(parent):
    spec = spec_from_file_location("strict_sdirk7_legacy_hermite", parent)
    mod = module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


def check(parent):
    mod = exact_parent(parent)
    U, V, Z = mod.QK.gens()
    half = fmpq(1, 2)

    def phi(x):
        return (-x*x*(2*x-1), Z*x*(x-1)**2*half,
                -Z**2*(x-2)*(x-1)*(2*x-1)*half,
                Z**3*(x-2)*(2*x*x-6*x+3)*half)

    def read_raw(e):
        p = s.Poly(e, mod.u, mod.v, mod.z, domain=s.QQ)
        return mod.QK.from_dict({a: fmpq(int(c.p), int(c.q)) for a,c in p.terms()})

    def rational(poly):
        return mod.QK.from_dict(poly.to_dict())

    h = (1, -2*Z, Z**2*half, 4*Z**2, -Z**3, Z**4*half**2)
    tail = (3*Z**8-144*Z**7+2712*Z**6-25920*Z**5+135600*Z**4
            -389760*Z**3+584640*Z**2-403200*Z+100800)
    assert tail == 48 * bilinear(B, h, h)  # 1209600/25200
    q, p = mod.causal("A", "A")
    q0, r0, old_generic = mod.causal_core()
    assert 5040 * read_raw(q) == rational(q0)
    assert 6096384000 * read_raw(p) == rational(mod.read(p))

    small = bilinear(G, phi(U), phi(V))
    assert tuple(small.degrees()) == (3, 3, 6)
    assert len(small.to_dict()) == 88
    # Full coefficient equality, not just agreement on common roots.
    assert rational(r0) == rational(q0)*tail - 112*Z**4*small
    assert len(r0.to_dict()) == 216

    small_int = mod.makeZ(small)
    _, AAV = q0.resultant(small_int, "v").factor()
    assert sorted((tuple(f.degrees()), int(k)) for f,k in AAV) == [((0,0,1),4),((18,0,30),1)], AAV
    aa_f = next(f for f,k in AAV if tuple(f.degrees()) == (18,0,30))
    assert aa_f == old_generic or aa_f == -old_generic

    q_mixed, p_mixed = (mod.read(e) for e in mod.causal("Z", "A"))
    zphi = (-2, Z*half, -Z**2, Z**3)
    small_mixed = bilinear(G, zphi, phi(V))
    assert tuple(small_mixed.degrees()) == (0, 3, 6)
    j = q_mixed.resultant(mod.makeZ(small_mixed), "v")
    _, zm = j.factor()
    assert sorted((tuple(f.degrees()), int(k)) for f,k in zm) == [((0,0,1),4),((0,0,30),1)], zm
    _, original = q_mixed.resultant(p_mixed, "v").factor()
    matching = [f for f,k in original if tuple(f.degrees()) == (0,0,30) and k == 1]
    assert len(matching) == 1
    zm_f = next(f for f,k in zm if tuple(f.degrees()) == (0,0,30))
    assert zm_f == matching[0] or zm_f == -matching[0]
    print("A/A: exact legacy Q and R, bare cubic (3,3,6), resultant z^4 times old degree-(18,30) factor")
    print("Z/A: bare cubic (3,6), resultant z^4 times old degree-30 z factor")


if __name__ == "__main__":
    check(Path(sys.argv[1]) if len(sys.argv)>1 else SEAM)
