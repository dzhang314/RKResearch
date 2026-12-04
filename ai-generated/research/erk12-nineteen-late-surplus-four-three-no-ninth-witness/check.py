"""Finite-free unit certificates for the eliminated ninth-stage parameter."""
from contextlib import redirect_stdout
from io import StringIO
from itertools import permutations, combinations
from math import isqrt
from pathlib import Path
from runpy import run_path

prior = Path(__file__).resolve().parent.parent/"erk12-nineteen-late-surplus-four-three-other-failure-honest"/"check.py"
with redirect_stdout(StringIO()):
    lib = run_path(str(prior))
for nm in ("trim", "add", "scale", "sub", "mul", "val", "inv", "divrem", "solve", "det", "fixed"):
    globals()[nm] = lib[nm]
base = trim.__globals__


# The outer polynomial variable below is the single unknown inlet parameter.
# Coercion and truncation are exact; there is no irreducibility assumption.
class A:
    def __init__(self, c=0):
        if isinstance(c, A):
            self.c = c.c
            return
        cs = c if isinstance(c, (list, tuple)) else [c]
        self.c = tuple(divrem(list(cs), modulus)[1] if modulus else trim(cs))
    def __add__(a, b):
        return A(add(a.c, A(b).c))
    __radd__ = __add__
    def __neg__(a):
        return A(scale(a.c, -1))
    def __sub__(a, b):
        return a+(-A(b))
    def __rsub__(a, b):
        return A(b)+(-a)
    def __mul__(a, b):
        return A(mul(a.c, A(b).c))
    __rmul__ = __mul__
    def __pow__(a, n):
        assert n >= 0
        v = A(1)
        for _ in range(n):
            v = v*a
        return v
    def __eq__(a, b):
        return a.c == A(b).c
    def matrix(a):
        assert modulus
        m = len(modulus)-1
        cols = [divrem([0]*i+list(a.c), modulus)[1] for i in range(m)]
        return [[v[i] if i < len(v) else 0 for v in cols] for i in range(m)]
    def norm(a):
        return det(a.matrix())
    def reciprocal(a):
        if not modulus:
            assert len(a.c) == 1
            return A(inv(a.c[0]))
        m = len(modulus)-1
        mat = a.matrix()
        assert det(mat)
        r = A(solve(mat, [1]+[0]*(m-1)))
        assert r*a == 1
        return r
    def __truediv__(a, b):
        return a*A(b).reciprocal()
    def __rtruediv__(a, b):
        return A(b)*a.reciprocal()


def sum0(a):
    return sum(a, A(0))


def resbase(f, m, g, n):
    assert len(f) <= m+1 and len(g) <= n+1
    rows = []
    for z, deg, nr in ((f, m, n), (g, n, m)):
        c = (list(z)+[0]*(deg+1-len(z)))[::-1]
        rows.extend([0]*i+c+[0]*(nr-1-i) for i in range(nr))
    return det(rows)


# Inner polynomials in a hypothetical model-row abscissa with coefficients
# in the entire parameter algebra A. A list is in ascending degree order.
def slim(cs):
    b = [A(v) for v in cs]
    while b and b[-1] == 0:
        b.pop()
    return b


def plus(f, g):
    return slim([(f[i] if i < len(f) else 0)+(g[i] if i < len(g) else 0)
                 for i in range(max(len(f), len(g)))])


def times(f, g):
    if not f or not g:
        return []
    h = [A(0)]*(len(f)+len(g)-1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i+j] += a*b
    return slim(h)


def sc(f, k):
    return slim([k*v for v in f])


def ev(f, x):
    v = A(0)
    for c in reversed(f):
        v = v*x+c
    return v


def integ(f):
    return slim([0]+[v/(i+1) for i, v in enumerate(f)])


def interp(xs, vs):
    out = []
    for i, v in enumerate(vs):
        h = [v]
        for j, a in enumerate(xs):
            if i != j:
                h = sc(times(h, [-a, 1]), 1/(xs[i]-a))
        out = plus(out, h)
    return out


def synthetic(f, a):
    q = []
    v = A(0)
    for c in reversed(f):
        q.append(v)
        v = c+a*v
    assert v == 0
    return slim(q[1:][::-1])


def res3(f, g):
    assert len(f) <= 4 and len(g) <= 4
    rows = []
    for z in (f, g):
        c = (z+[A(0)]*(4-len(z)))[::-1]
        rows.extend([A(0)]*i+c+[A(0)]*(2-i) for i in range(3))
    # Determinant by increasing row subsets, no division by a nonunit pivot.
    partial = {0: A(1)}
    for row in rows:
        new = {}
        for used, v in partial.items():
            for j, w in enumerate(row):
                if used & 1 << j or w == 0:
                    continue
                m = used | (1 << j)
                sign = (-1)**((used >> (j+1)).bit_count())
                new[m] = new.get(m, A(0))+sign*v*w
        partial = new
    return partial.get(63, A(0))


for ell in (1021, 2237):
    base["ell"] = ell
    modulus = None
    assert all(ell % d for d in range(2, isqrt(ell)+1))
    roots = [i for i in range(ell) if val(fixed, i) == 0]
    assert len(roots) == 5
    dims = [0, 0]
    norms = [1, 1]
    for beta, eps in permutations(roots, 2):
        rho = [-1]
        for r in roots:
            if r not in (beta, eps):
                rho = mul(rho, [-r, 1])
        for mode in range(2):
            modulus = None
            t = A([0, 1])
            E = A(2*eps)/beta if mode == 0 else t
            S = t if mode == 0 else E*(A(beta)/eps)
            if mode == 0:
                L = [E**2/(j+4)-(2+S)*E/(j+3)+2*S/(j+2) for j in range(3)]
            else:
                k = A(beta)/eps
                L = [E/(j+4)-(2+k*E)/(j+3)+2*k/(j+2) for j in range(3)]
            B, K = E*L[1]-L[0], E*L[2]-L[1]
            assert resbase(B.c, 1+mode, K.c, 1+mode)
            ds = sum0(rho[i]*eps**i*E**(3-i) for i in range(4))
            R = (ds*L[2]*K-(rho[2]*eps**2+rho[1]*eps*E+rho[0]*E**2)*K**2
                 -(rho[1]*eps+rho[0]*E)*K*B-rho[0]*B**2)
            raw = ds*K*(L[0]*L[2]-L[1]**2)+sum0(rho[i]*(eps*K)**i*B**(3-i) for i in range(4))
            assert raw == (E*K-B)*R
            assert len((E*K-B).c) == 2+2*mode
            assert len(R.c) == 3+2*mode
            old = [E.c,S.c,B.c,K.c]
            modulus = trim(scale(R.c, inv(R.c[-1])))
            dims[mode] += len(modulus)-1
            E, S, B, K = (A(v) for v in old)
            s = A(eps)/E
            y = E*K/B
            w3 = ev(slim(rho), s)
            P = [A(rho[i])*s**i/w3 for i in range(4)]
            a, b = (S, A(2)) if not mode else (A(2), S)
            W0 = sc(slim([0, 0, 0, -20, 15, -3]), A(1)/12)
            W1 = sc(slim([14, -3, -3]), A(1)/12)
            G = times(times(slim([0, 1]), slim([-2, 1])), [-S, 1])
            tap = ev(integ(times(G, [-1, 1])), E)/((y-2)*(y-S)*y*(y-1))
            Ly = (ev(integ(sc(W0, -1)), E)/tap+ev(W0, y))/ev(P, y)+ev(W1, y)
            quad = interp([A(1), a, y], [A(0), ev(W0, a)/ev(P, a)+ev(W1, a), Ly])
            qb = (ev(quad, b)-ev(W1, b))/ev(W0, b)
            ys, iv, nv = [], [], []
            for F in (G, [A(0)]+G, [A(0), A(0)]+G, sc(W0, -1)):
                I = integ(F)
                d = interp([A(1), a, y, b], [-ev(I, 1), -ev(I, a)/ev(P, a),
                                              -ev(I, y)/ev(P, y), -qb*ev(I, b)])
                h = plus(I, times(P, d))
                for r in [A(1), a, y]:
                    h = synthetic(h, r)
                assert len(h) <= 4
                ys.append(h)
                iv.append(ev(I, E))
                nv.append(ev(F, E))
            minors = []
            for i, j, k in combinations(range(4), 3):
                z = plus(sc(ys[i], iv[j]*nv[k]-iv[k]*nv[j]),
                         sc(ys[j], iv[k]*nv[i]-iv[i]*nv[k]))
                minors.append(plus(z, sc(ys[k], iv[i]*nv[j]-iv[j]*nv[i])))
            cert = res3(minors[0], plus(minors[1], plus(minors[2], minors[3])))
            norm = cert.norm()
            assert norm
            norms[mode] = norms[mode]*norm % ell
    assert dims == [40, 80]
    print("split prime", ell, "full parameter dimensions", *dims, "stage-ten resultant norms", *norms)
print("both repeated-pair placements: all 120 parameter multiplicities covered; no excluded denominators")
print("ninth-stage honest witness impossible; genuine other failure is always physical 10 or 11")
