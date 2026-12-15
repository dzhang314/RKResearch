"""Grouped SDIRK10: no old first live clock. Python 3 + SymPy; no optimization."""
from itertools import product
from pathlib import Path
from runpy import run_path

import sympy as s

if not __debug__:
    raise RuntimeError("Assertions are part of this certificate.")

# Reuse the existing terminal functionals, sealed packet and first-two-row checks.
last = run_path(str(Path(__file__).with_name("sdirk16-last-gate.py")))
from witness import Ball, dot, hull, peval, pmul, shift
one, zero, m, det, gate, penult, quadratic, sylvester = (
    last[name] for name in "one zero m det gate penult quadratic sylvester".split())
old = last["data"]
X, a, b, y, z, k, mu, num, eq, ratio, coprime = (
    old[name] for name in "X a b y z k mu num eq ratio coprime".split())


def boxes(p, count):
    ii = p.intervals(eps=s.Rational(1, 2**300))
    assert len(ii) == count and all(v == 1 for _, v in ii)
    return [Ball(int(s.floor(l*Ball.unit)), int(s.ceiling(r*Ball.unit)))
            for (l, r), _ in ii]


def check(v, tag):
    assert not v.contains0(), (tag, v)
    gap = min(abs(v.lo), abs(v.hi))
    minima[tag] = min(minima.get(tag, 0), gap.bit_length()-1-Ball.bits)


def terminal(y, z, K):
    wy, wz = -shift(K, y), -shift(K, z)
    check(wy, "wy")
    tail = [wy*z**j-wz*y**j for j in range(5)]
    return quadratic(lambda t: gate(t, tail)), tail, wz


def regular(y, z, x, gx):
    # Old labels are 1,y,x; h(1)=2*g1*(1-x), h(x)=2*gx*(1-x).
    K = pmul([-y, one], [2*gx-x, one-2*gx])
    F, _, _ = terminal(y, z, K)
    check(peval(F, one), "last 1")
    check(peval(F, x), "last x")
    L = hull([one, z, y, x])
    C = penult(L)
    check(det([F, C+[zero], [zero]+C]), "penult fresh")
    U = [dot(m[1:], L), -dot(m, L)]
    V = [dot(m[2:], L), -dot(m[1:], L)]
    for other, label in ((x, "1"), (one, "x")):
        L0 = hull([y, z, other])
        A, B = penult([zero]+L0), penult(L0)
        Q = [v-w for v, w in zip(pmul(U, A), pmul(V, B))]
        check(sylvester(F, Q), "penult "+label)


# Regular rank two: the first live row gives the filter P on a.
# On the allowed K, the first two live rows have rank at most one.
minima = {}
D = a**3-7*a*a+10*a-2
bad = 4*a**3-24*a*a+39*a-17
for B, T, Q in (
    (4-a, 0, X**2-4*X+2),
    (2*a-1, -2*(a-1)*(3*a-5)/D,
     X**2-2*(a-1)*(2*a-3)*X/(a-2)**2+2*(a-1)**2/((a-3)*(a-2))),
):
    sites = (1, a, B)
    g = (s.Rational(1, 2), 2*a-1-a*a/2, 2*B-1-B*B/2+T*(a-1))
    for i in (1, 2):
        Y = sites[i]
        c = num(mu(Q, Y))
        coprime(c, num(g[1]))
        if T != 0 and i == 2:
            # g3=0 would force (Lg)3=0 by the undivided old equation.
            eq(g[2], g[1]*bad/D)
            c = s.exquo(c, bad, a)
        P = s.Poly(c, a).sqf_part()
        cols = [(X-Y)*X**j for j in range(3)]
        rows = [[mu(w, t) for w in cols] for t in (Y, z)]
        rows.append([s.Matrix([[h, t*h, w.subs(X, t)] for h, t in zip(g, sites)]).det()
                     for w in cols])
        R = s.exquo(num(s.Matrix(rows).det()), z-Y, z)
        W = s.Poly(s.resultant(P.as_expr(), R, a), z).sqf_part()
        na, nz = (3, 6) if T == 0 else ((5, 15) if i == 1 else (3, 9))
        assert (P.degree(), W.degree()) == (na, nz)
        # Keep only Cartesian boxes on which the divided minor can vanish.
        terms = s.Poly(R, a, z, domain=s.QQ).clear_denoms(convert=True)[1].terms()
        kept = 0
        for aa, zz in product(boxes(P, na), boxes(W, nz)):
            if not sum(int(h)*aa**j*zz**l for (j, l), h in terms).contains0():
                continue
            bb = 4-aa if T == 0 else 2*aa-1
            tt = zero if T == 0 else -2*(aa-1)*(3*aa-5)/(aa**3-7*aa*aa+10*aa-2)
            g2, g3 = 2*aa-1-aa*aa/2, 2*bb-1-bb*bb/2+tt*(aa-1)
            yy, xx, gx = (aa, bb, g3) if i == 1 else (bb, aa, g2)
            check(zz-yy, "z-y")
            regular(yy, zz, xx, gx)
            kept += 1
        print("regular: b =", B, "y =", Y, "retained", kept, "of", na*nz)
        assert kept == 3*na
print("regular: lower binary exponents", minima)
assert min(minima.values()) >= -32


def exceptional(y, b, z):
    H = hull([y, b])
    K = pmul(H, [-shift([zero]+H, b), shift(H, b)])
    F, tail, wz = terminal(y, z, K)
    d3 = -(b**3-9*b*b+18*b-6*one)/3
    r = (b**3-6*b*b+12*b-4)/(b*b)
    uy = -shift(hull([b, r]), y)
    check(d3, "d3")
    check(uy, "uy")
    check(y-b, "y-b")
    check(z-b, "z-b")
    e = [b**j for j in range(5)]
    J = quadratic(lambda t: gate(t, e))
    check(sylvester(F, J), "last not b")
    tail2 = [d3*(z-b)*c+wz*uy*(z-y)*q for c, q in zip(tail, e)]
    check(gate(b, tail2), "last b")


minima = {}
A, H, V = old["A"], old["H"], old["V"]
minor = old["minor"]
eq(old["d"], -(b**3-9*b**2+18*b-6)/3)
eq(old["u"], -mu((X-b)*(X-old["r"]), y))
M = old["m"] + [s.cancel(minor(V[0], V[2], V[4]))]
# y=a=0: M012 has lost its k term. Use M013 against M014 directly.
N0 = [num(f.subs(y, 0)) for f in M[:3]]
Z0 = z**2-(b+4)*z+2*b
ratio(N0[0], b**4*z*(z-b)*Z0)
assert s.degree(N0[1], k) == s.degree(N0[2], k) == 1
coprime(s.resultant(s.resultant(N0[1], N0[2], k), Z0, z), num(A))
print("exceptional y=a=0 excluded")

N = [num(f.subs(y, A)) for f in M]
assert all(s.degree(f, k) == 1 for f in N)
ratio(N[0].coeff(k), b**2*(b-2)**4*(b*b-5*b+2)**4*num(A)**2)
R = [s.resultant(N[0], f, k) for f in N[1:]]
F = []
# Keep both pivot choices: the quotients depend only on b and are coprime,
# so simultaneous vanishing really does force the common bivariate factor.
for u, v in zip(R[:2], R[2:]):
    w = s.gcd(u, v)
    c, d = s.exquo(u, w, b, z), s.exquo(v, w, b, z)
    assert not c.has(z) and not d.has(z)
    coprime(c, d)
    F.append(w)
guard = b**2*(z-b)*(b-2)**3*(b*b-5*b+2)**3*H**2*num(z-A)
ratio(s.gcd(*F), guard)
F = [s.exquo(f, guard, b, z) for f in F]
assert [s.degree(f, z) for f in F] == [3, 2]
L = s.subresultants(*F, z)[-2]
L = s.Poly(L, b, z, domain=s.QQ).clear_denoms(convert=True)[1].as_expr()
assert s.degree(L, z) == 1
E = s.resultant(*F, z)
P = s.Poly(s.exquo(E, b**2*(b-2)**4*(b*b-5*b+2)**4*H**3*num(A)**4, b), b)
assert P.degree() == 36
C, D = [s.Poly(c, b, domain=s.ZZ) for c in s.Poly(L, z).all_coeffs()]
coprime(C.as_expr(), P.as_expr())


def at(p, bb):
    return peval([Ball.fromval(int(c)) for c in reversed(p.all_coeffs())], bb)


for bb in boxes(P, 12):
    yy = 3+2*(bb-1)/(bb*bb-4*bb+2)
    zz = -at(D, bb)/at(C, bb)
    exceptional(yy, bb, zz)
print("exceptional: 12 real b roots; lower binary exponents", minima)
assert min(minima.values()) >= -83
