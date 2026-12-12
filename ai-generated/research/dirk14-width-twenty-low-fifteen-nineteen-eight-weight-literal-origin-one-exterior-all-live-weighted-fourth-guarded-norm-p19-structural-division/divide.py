#!/usr/bin/env python3
"""First check only: exact structural division of the fixed mod-19 norm."""

import ast
import json
from hashlib import sha256
from itertools import permutations
from math import comb, prod
from os import environ, pathsep
from pathlib import Path
from sys import argv

from flint import nmod_poly

P = 19
BASE = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-"
CMP = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-comparison-norm"
RAW = BASE + "two-cubic-resultant-p19-preflight"
CAP = BASE + "guarded-norm-sharp-degree"
REC = BASE + "guarded-norm-p19-reconstruction-receipt"
PINS = {
    CMP: "b0f149426965e78bd56daa3d39c60937237b21c5a8ff8a37fbe5db6c00f361c5",
    RAW: "b680a708842d4b69bc318cc3ee53c4a0b324ded71c5328eb453ec55418376beb",
    CAP: "8acab21a3edc4320d276d574909524246a70dffbc4778286d5b6c3a080c14697",
    REC: "307ece3912d794e8c2730254cdbb9b5caf7880b31eb6c915a451e3d984f12f1a",
}
CMP_SRC = "a936c5e6a84413405bb92cb93da4ca597590d2d445654a6d62586eabf9c930ef"
REC_OUT = "d0484f4598fd6144ae6e7b5648c77f374114fb70939b9caca2fbda9257120e7d"
RAW_COEFFICIENTS = "045518daa8167fa38ec445213c3ecb8c1655d88ae2e9de043110bbe842afd69c"


def digest(data):
    return sha256(data).hexdigest()


def jtext(o):
    return json.dumps(o, ensure_ascii=True, separators=(",", ":"))


def coefficient_hash(c):
    return digest(jtext(c).encode("ascii"))


def checked_inputs():
    here = Path(__file__).resolve().parent
    rows = (here / "PINNED.tsv").read_text().splitlines()
    assert rows[0] == "packet\tmanifest_sha256" and len(rows) == 5
    pins = dict(s.split("\t") for s in rows[1:])
    assert pins == PINS
    roots = tuple(Path(s).resolve() for s in
                  environ.get("RK_M5_INPUT_ROOTS", str(here.parent)).split(pathsep))
    parents = {}
    for name, pin in pins.items():
        parents[name] = next(root / name for root in roots
                             if (root / name / "SHA256SUMS").is_file()
                             and digest((root / name / "SHA256SUMS").read_bytes()) == pin)

    # Read only the two audited polynomial-generator definitions. Do not run
    # the comparison parent's unrelated mathematical evaluations or main.
    source = (parents[CMP] / "replay.py").read_bytes()
    assert digest(source) == CMP_SRC
    defs = [node for node in ast.parse(source).body if isinstance(node, ast.FunctionDef)
            and node.name in ("legendre", "jacobi")]
    assert [node.name for node in defs] == ["legendre", "jacobi"]
    words = {"__name__": "checked_hull_polynomials", "comb": comb}
    exec(compile(ast.Module(body=defs, type_ignores=[]), CMP + "/replay.py", "exec"), words)
    j6, j7 = words["jacobi"](6), words["jacobi"](7)
    assert len(j6) == 7 and len(j7) == 8
    assert (j6[0], j7[0], j6[-1], j7[-1]) == (7, -8, 1716, 6435)

    receipt = (parents[REC] / "expected-reconstruction.txt").read_bytes()
    assert digest(receipt) == REC_OUT
    rows = receipt.decode("ascii").splitlines()
    meta, = [json.loads(s[15:]) for s in rows if s.startswith("reconstruction ")]
    coeff, = [json.loads(s[13:]) for s in rows if s.startswith("coefficients ")]
    assert meta == {"grid": 6859, "cubic_representatives": 2280, "H_degree": 6739,
                    "degree": 6720, "leader": 3, "constant": 13,
                    "norm_sha256": RAW_COEFFICIENTS}
    assert len(coeff) == 6721 and coeff[-1] == 3 and coeff[0] == 13
    assert all(type(c) is int and 0 <= c < P for c in coeff)
    assert coefficient_hash(coeff) == RAW_COEFFICIENTS
    return coeff, j6, j7


def monic_hull(t, j6, j7):
    leading_unit = pow(j7[-1], -1, P)
    w = [(j7[i] + t * j6[i]) * leading_unit % P for i in range(7)] + [1]
    assert len(w) == 8 and w[7] == 1
    return w


def determinant_elimination(rows):
    a = [row[:] for row in rows]
    n = len(a)
    assert all(len(row) == n for row in a)
    ans = 1
    for i in range(n):
        k = next((k for k in range(i, n) if a[k][i] != 0), None)
        if k is None:
            return 0
        if k != i:
            a[i], a[k] = a[k], a[i]
            ans = -ans
        p = a[i][i]
        ans = ans * p % P
        pinv = pow(p, -1, P)
        for k in range(i + 1, n):
            q = a[k][i] * pinv % P
            for j in range(i + 1, n):
                a[k][j] = (a[k][j] - q * a[i][j]) % P
            a[k][i] = 0
    return ans % P


def disc_sylvester(w):
    f = w[::-1]
    g = [i * w[i] % P for i in range(7, 0, -1)]
    assert f[0] == 1 and g[0] == 7
    rows = [[0] * i + f + [0] * (5-i) for i in range(6)]
    rows += [[0] * i + g + [0] * (6-i) for i in range(7)]
    return -determinant_elimination(rows) % P


def disc_multiplication(w, signed_permutations):
    # Columns are coefficients of X^j W'(X) modulo the monic W.
    # If W has repeated roots, the determinant still gives its discriminant.
    g = [i * w[i] % P for i in range(1, 8)]
    cols = []
    for j in range(7):
        a = [0] * j + g
        for k in range(len(a) - 1, 6, -1):
            z = a[k]
            for l in range(7):
                a[k-7+l] = (a[k-7+l] - z * w[l]) % P
        cols.append(a[:7])
    z = sum(sgn * prod(cols[j][perm[j]] for j in range(7))
            for perm, sgn in signed_permutations)
    return -z % P


def convolution(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] = (out[i+j] + x*y) % P
    return out


def interpolate_newton(ys):
    assert len(ys) == 19
    X = nmod_poly([0, 1], P)
    a, fall, fac = nmod_poly([0], P), nmod_poly([1], P), 1
    diff = ys[:13]
    for i in range(13):
        a += (diff[0] * pow(fac, -1, P) % P) * fall
        fall *= X - i
        fac = fac * (i+1) % P
        diff = [(b-a) % P for a,b in zip(diff, diff[1:])]
    assert a.degree() <= 12
    return [int(a[i]) if i <= a.degree() else 0 for i in range(13)]


def interpolate_lagrange(ys):
    assert len(ys) == 19
    out = [0] * 13
    for i in range(13):
        l, scale = [1], 1
        for j in range(13):
            if i != j:
                l = convolution(l, [-j, 1])
                scale = scale * (i-j) % P
        coef = ys[i] * pow(scale, -1, P) % P
        for j, c in enumerate(l):
            out[j] = (out[j] + coef*c) % P
    return out


def evaluate(c, t):
    z = 0
    for a in reversed(c):
        z = (t*z+a) % P
    return z


def small_division(a, b):
    # Independent descending long division by the actual nonmonic b.
    assert b[-1] != 0 and len(a) >= len(b)
    x, d = a[:], len(b)-1
    q = [0] * (len(x)-d)
    lead = pow(b[-1], -1, P)
    for k in range(len(q)-1, -1, -1):
        c = x[k+d] * lead % P
        q[k] = c
        for j, bj in enumerate(b):
            x[k+j] = (x[k+j] - c*bj) % P
        assert x[k+d] == 0
    return q, x[:d]


def divide_direct(original, c0, disc):
    result = original
    for name, n, small in (("C0", 120, c0), ("disc", 20, disc)):
        for i in range(n):
            result, rem = small_division(result, small)
            if any(rem):
                raise ValueError(("nonzero structural remainder", name, i, rem))
    return nmod_poly(result, P)


def main(direct):
    original, j6, j7 = checked_inputs()
    c0 = [-j7[0] * pow(j7[-1], -1, P) % P,
          -j6[0] * pow(j7[-1], -1, P) % P]
    assert c0[1] != 0 and evaluate(c0, 8*pow(7, -1, P)%P) == 0
    if direct:
        signs = [(perm, (-1)**sum(perm[i] > perm[j] for i in range(7) for j in range(i+1,7)))
                 for perm in permutations(range(7))]
        assert len(signs) == 5040
        values = [disc_multiplication(monic_hull(t, j6, j7), signs) for t in range(P)]
        disc = interpolate_lagrange(values)
    else:
        values = [disc_sylvester(monic_hull(t, j6, j7)) for t in range(P)]
        disc = interpolate_newton(values)
    print("C0 coefficients " + jtext(c0), flush=True)
    print("monic-hull discriminant coefficients " + jtext(disc), flush=True)
    assert disc[-1] != 0 and len(disc) == 13
    assert [evaluate(disc, t) for t in range(P)] == values

    scale_poly = nmod_poly(c0, P)**120 * nmod_poly(disc, P)**20
    assert scale_poly.degree() == 360 and scale_poly[360] != 0
    assert int(scale_poly[360]) == pow(c0[1], 120, P)*pow(disc[12], 20, P)%P
    n0 = nmod_poly(original, P)
    if direct:
        q = divide_direct(original, c0, disc)
    else:
        q, remainder = divmod(n0, scale_poly)
        if remainder:
            raise ValueError(("nonzero structural remainder", [int(remainder[i])
                             for i in range(remainder.degree()+1)]))
    assert q.degree() == 6360 and q*scale_poly == n0
    coeff = [int(q[i]) for i in range(6361)]
    leader = coeff[-1]
    assert leader != 0 and leader*int(scale_poly[360]) % P == original[-1]
    monic_coeff = [v * pow(leader, -1, P) % P for v in coeff]
    print("input coefficient sha256 " + RAW_COEFFICIENTS)
    print("monic-hull discriminant samples " + jtext(values))
    print("exact structural divisor " + jtext(
        {"degree": 360, "leader": int(scale_poly[360]),
         "sha256": coefficient_hash([int(scale_poly[i]) for i in range(361)])}))
    print("exact quotient " + jtext(
        {"degree": 6360, "leader": leader, "constant": coeff[0],
         "sha256": coefficient_hash(coeff), "monic_sha256": coefficient_hash(monic_coeff)}))
    print("coefficients " + jtext(coeff))
    print("Exact recombination; retained all remaining factors and every boundary fiber.")
    print("No new norm values, factorization, root scan, fifth companion, or parameter exclusion.")


if __name__ == "__main__":
    assert argv[1:] in ([], ["direct"])
    main(bool(argv[1:]))
