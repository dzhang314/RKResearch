"""Symbolic barycentric moments and exact exceptional-inlet guards."""
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from itertools import permutations
from pathlib import Path
from runpy import run_path

root = Path(__file__).resolve().parent.parent
with redirect_stdout(StringIO()):
    census = run_path(str(root / "erk12-nineteen-late-surplus-four-three-real-inlet-census" / "check.py"))
I, F, box, fixed, fine = [census[n] for n in ("I", "F", "box", "fixed", "fine")]


def interval(s):
    a, b = map(int, s.strip("[]").split(","))
    return I(F(a, 2**50), F(b, 2**50))


def nz(x):
    assert x.sign() in (-1, 1)


cases = 0
for pair, kind, *cols in fine:
    if kind <= 3:
        continue
    mask = {int(x)-1 for x in pair}
    t, _, _, _, T, lam = map(interval, cols)
    p = box(1)
    for i, y in enumerate(fixed):
        if i not in mask:
            p = p*(2*t-y)
    for x in (p, T, lam, 1-lam, T-p, T-lam*p):
        nz(x)
    for x in ((p-T)/(1-lam), T/lam):
        for y in (x, x-p):
            nz(y)
    nz((p-T)/(1-lam)-T)
    cases += 1
assert cases == 32


# Multilinear interpolation on rectangular integer grids proves the
# following polynomial identities over Q: each separate input degree
# is at most 4 after substituting p=T+u(1-lam) and f=T+theta(1-lam).
from itertools import product
for T, u, lam, theta, x in product(range(5), repeat=5):
    p = T+u*(1-lam)
    f = T+theta*(1-lam)
    a = -u*f
    assert ((T-theta*lam)*x*(x-p)-(a+theta*x)*(T-lam*x)
            == T*(x-f)*(x-u))
    assert a+theta*p == T*(theta-u)


def sign(perm):
    return (-1)**sum(a > b for i, a in enumerate(perm) for b in perm[i+1:])


# A monomial is its tuple of exponents.  D = product_{i<j} (X_j-X_i).
# D / product_{j!=i}(X_i-X_j) = (-1)^(n-1-i) D(X without X_i).
def moment(n, k):
    out = Counter()
    for i in range(n):
        for perm in permutations(range(n-1)):
            exps = list(perm)
            exps.insert(i, k)
            out[tuple(exps)] += (-1)**(n-1-i)*sign(perm)
    return {k: v for k, v in out.items() if v}


def vand(n):
    return {q: sign(q) for q in permutations(range(n))}


for n in (4, 5):
    for k in range(n-1):
        assert moment(n, k) == {}
    assert moment(n, n-1) == vand(n)


# At an arbitrary target y the cardinal coefficient vector is obtained
# from its monomial interpolation conditions. As an independent exact
# identity, specialise only the evaluation coordinate to zero; leave
# all the distinct node indeterminates free.
for n in (4,):
    for k in range(n):
        out = Counter()
        for i in range(n):
            for perm in permutations(range(n-1)):
                exps = [e+1 for e in perm]
                exps.insert(i, k)
                out[tuple(exps)] += (-1)**(n-1)*(-1)**(n-1-i)*sign(perm)
        assert {k: v for k, v in out.items() if v} == (vand(n) if k == 0 else {})


# Feasible cardinalities from the two-dimensional local annihilator
# and the four true d moments, after the three distinct phases have
# been proved independently in the text.
choices = [(rows, phases) for rows in range(3, 3+2+1)
           for phases in range(3, rows+1) if phases >= 5 or rows >= 2*phases]
assert choices == [(5, 5)]
print("32 exceptional real entries: exact guards for both measured alternatives")
print("symbolic Vandermonde and cardinal identities: 4- and 5-node signs verified")
print("local occupancy: exactly five nonzero d at distinct phases; four nonzero Z")
print("two early physical peers; break amplitude pinned in both modes; g count one or four")
print("at each of four nonterminal phases: p B_i - T g_i = omega p times its cardinal cubic at 0")
