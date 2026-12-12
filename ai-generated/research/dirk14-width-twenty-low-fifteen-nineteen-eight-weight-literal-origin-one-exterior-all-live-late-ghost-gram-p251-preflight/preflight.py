#!/usr/bin/env python3
"""Finite p251 preflight of the homogeneous late-ghost Gram norm.

This only reconstructs the norm modulo p251 and reports its factors and
bad-fiber flags. It performs no screen at roots of those factors.
"""
from hashlib import sha256
from itertools import combinations
from math import lcm
from os import environ, pathsep
from pathlib import Path
from sys import argv

from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx, nmod_poly

BASE = "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-"
CMP = BASE + "comparison-norm"
P, CAP, DEN = 251, 240, 420


def load_checked_comparison():
    here = Path(__file__).resolve().parent
    pins = dict(line.split("\t") for line in
                (here/"PINNED.tsv").read_text().splitlines()[1:])
    roots = tuple(Path(r).resolve() for r in
                  environ.get("RK_M5_INPUT_ROOTS", str(here.parent)).split(pathsep))
    d = next(r/CMP for r in roots if (r/CMP/"SHA256SUMS").is_file() and
             sha256((r/CMP/"SHA256SUMS").read_bytes()).hexdigest() == pins[CMP])
    manifest = {name: digest for digest, name in
                (line.split(maxsplit=1)
                 for line in (d/"SHA256SUMS").read_text().splitlines())}
    source = (d/"replay.py").read_bytes()
    assert sha256(source).hexdigest() == manifest["replay.py"]
    ns = {"__name__": "checked_parent"}
    exec(compile(source, CMP+"/replay.py", "exec"), ns)
    return ns


def digest(poly):
    return sha256(",".join(str(int(c)) for c in poly.coeffs()).encode()).hexdigest()


def gram(roots3, r, direct):
    a, b, c = roots3
    if direct:
        # Coefficients of the monic cubic, in ascending powers of x.
        coeff = [1]
        for u in roots3:
            nxt = [0]*(len(coeff)+1)
            for i, v in enumerate(coeff):
                nxt[i] -= u*v
                nxt[i+1] += v
            coeff = nxt
        powers = (1, r, r*r, r**3)
        z = [sum(v*(DEN//(j+i+2))*powers[i] for i, v in enumerate(coeff))
             for j in range(3)]
    else:
        e1, e2, e3 = a+b+c, a*b+a*c+b*c, a*b*c
        z = [(DEN//(j+5))*r**3 - (DEN//(j+4))*e1*r**2
             + (DEN//(j+3))*e2*r - (DEN//(j+2))*e3 for j in range(3)]
    return z[0]*z[2]-z[1]**2


def samples(cmp, direct):
    K = fmpz_mod_poly_ctx(P)
    J6, J7 = tuple(cmp["J6"]), tuple(cmp["J7"])
    assert (len(J6), len(J7)) == (7, 8) and J7[-1] == 6435
    assert (7*J7[-1]) % P and P-1 > CAP
    assert all(DEN % d == 0 for d in range(2, 8))
    fields = {}
    ys, repeated, zeros = [], [], []
    for t in range(P):
        w = [a+t*b for a,b in zip(J7, J6+(0,))]
        W = K(w)
        assert W.degree() == 7
        fac = W.factor()[1]
        assert sum(f.degree()*e for f,e in fac) == 7
        if any(e>1 for _,e in fac):
            repeated.append(t)
        if W[0] == 0:
            zeros.append(t)
        m = lcm(*(f.degree() for f,_ in fac))
        assert m in (1,2,3,4,5,6,7,10,12)
        if m not in fields:
            fields[m] = fq_default_poly_ctx(
                fq_default_ctx(P, m, var="u", fq_type="FQ_NMOD"))
        roots = cmp["split"](fields[m], w, True)
        assert len(roots) == 7
        val, count = 1, 0
        for j, r in enumerate(roots):
            for a,b,c in combinations([u for i,u in enumerate(roots) if i!=j],3):
                val *= gram((a,b,c), r, direct)
                count += 1
        assert count == 140
        cs = list(map(int, val.to_list()))
        assert all(c == 0 for c in cs[1:])
        ys.append(cs[0] if cs else 0)
    assert len(ys) == P
    return ys, repeated, zeros, sorted(fields)


def sylvester_det(cmp, t):
    # Both leading coefficients are units in this characteristic.
    w = [(a+t*b) % P for a,b in zip(cmp["J7"], cmp["J6"]+[0])]
    v = [(i*w[i]) % P for i in range(1, 8)]
    assert w[-1] and v[-1]
    A = [[0]*i+w[::-1]+[0]*(5-i) for i in range(6)]
    A += [[0]*i+v[::-1]+[0]*(6-i) for i in range(7)]
    assert len(A) == 13 and all(len(row) == 13 for row in A)
    ans = 1
    for j in range(13):
        k = next((i for i in range(j, 13) if A[i][j]), None)
        if k is None:
            return 0
        if k != j:
            A[k], A[j] = A[j], A[k]
            ans = -ans
        v = A[j][j]
        ans = ans*v % P
        vinv = pow(v, -1, P)
        for i in range(j+1, 13):
            c = A[i][j]*vinv % P
            for k in range(j+1, 13):
                A[i][k] = (A[i][k]-c*A[j][k]) % P
            A[i][j] = 0
    return ans


def preflight(cmp, direct):
    ys, repeated, zeros, fields = samples(cmp, direct)
    cmp["DEGREE"] = CAP
    N = cmp["interpolate"](ys, P, direct)
    assert N.degree() <= CAP and all(N(t) == a for t,a in enumerate(ys))

    # In the Sylvester determinant all 13 rows are affine in the
    # parameter. Fourteen samples therefore recover the exact polynomial.
    cmp["DEGREE"] = 13
    disc = cmp["interpolate"]([sylvester_det(cmp, t) for t in range(14)], P, False)
    zero = nmod_poly([cmp["J7"][0], cmp["J6"][0]], P)
    assert [t for t in range(P) if disc(t) == 0] == repeated
    assert [t for t in range(P) if zero(t) == 0] == zeros

    print(f"p={P}; {P} samples; {P*140} role evaluations; splitting degrees {fields}")
    print(f"Hull repeated-root samples {repeated}; zero-root samples {zeros}")
    if N.degree() < 0:
        print("Zero reduced norm; p251 is unusable for the proposed leading-unit argument.")
        return
    d = N.degree()
    lead, fs = N.factor()
    fs = sorted(fs, key=lambda fe:(fe[0].degree(), tuple(map(int, fe[0].coeffs()))))
    assert int(lead) == int(N[d])
    recon = nmod_poly([int(lead)], P)
    K = fmpz_mod_poly_ctx(P)
    for f,e in fs:
        assert e>=1 and K(list(map(int,f.coeffs()))).is_irreducible()
        recon *= f**e
    assert recon == N
    print(f"Reduced degree {d}; leader {N[d]}; degree cap attained {d==CAP}")
    print(f"Norm coefficient sha256 {digest(N)}")
    for f,e in fs:
        print(f"factor degree {f.degree()} exponent {e}; "
              f"hull repeated {disc.gcd(f).degree()>0}; "
              f"hull zero {zero.gcd(f).degree()>0}; sha256 {digest(f)}")
    print("Preflight only: no norm-factor fields or companion-polynomial tests run.")


if __name__ == "__main__":
    assert argv[1:] in ([], ["direct"])
    preflight(load_checked_comparison(), bool(argv[1:]))
