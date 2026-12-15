"""Grouped SDIRK10: the second live clock cannot be old. Run Python 3 + SymPy."""
from itertools import product
from math import isqrt
from pathlib import Path
from runpy import run_path

import sympy as s

if not __debug__:
    raise RuntimeError("Assertions are part of this certificate.")

last = run_path(str(Path(__file__).with_name("sdirk16-last-gate.py")))
from witness import Ball, dot, hull, peval, pmul, shift
one, zero, m, D, det, gate, quadratic = (
    last[name] for name in "one zero m D det gate quadratic".split())
old = last["data"]
X, a, b, y, z, k, mu, num, eq, ratio, coprime = (
    old[name] for name in "X a b y z k mu num eq ratio coprime".split())


def check(v, tag):
    assert not v.contains0(), (tag, v)
    gap = min(abs(v.lo), abs(v.hi))
    minima[tag] = min(minima.get(tag, 0), gap.bit_length()-1-Ball.bits)


def boxes(p, count):
    ii = p.intervals(eps=s.Rational(1, 2**300))
    assert len(ii) == count and all(n == 1 for _, n in ii)
    return [Ball(int(s.floor(l*Ball.unit)), int(s.ceiling(r*Ball.unit)))
            for (l, r), _ in ii]


def pairs(eqs, v, t, excluded, degree, count, exceptional=False):
    # Necessary t, v from elimination. A specializing common root kills
    # both the Sylvester determinant and the linear subresultant.
    P = s.Poly(s.resultant(*eqs, v), t).sqf_part().as_expr()
    P = s.cancel(P/s.gcd(P, excluded))
    L = s.subresultants(*eqs, v)[-2]
    assert s.degree(L, v) == 1
    L = s.Poly(L, v, t, domain=s.QQ).clear_denoms(convert=True)[1].as_expr()
    C, B = [s.Poly(c, t, domain=s.ZZ) for c in s.Poly(L, v).all_coeffs()]
    coprime(C.as_expr(), P)
    if exceptional:
        # Remove only factors forcing v=t or v^2-4v+2=0.
        bad = (B+t*C)*(B**2+4*B*C+2*C**2)
        P = s.cancel(P/s.gcd(P, bad.as_expr()))
    assert s.degree(P, t) == degree

    def value(p):
        return peval([Ball.fromval(int(c)) for c in reversed(p.all_coeffs())], tt)

    for tt in boxes(s.Poly(P, t), count):
        yield tt, -value(B)/value(C)


def terminal_roots(F):
    c0, c1, c2 = F
    check(c2, "leading")
    disc = c1*c1-4*c2*c0
    check(disc, "discriminant")
    if disc.hi < 0:
        return
    d = Ball(isqrt(disc.lo*Ball.unit), isqrt(disc.hi*Ball.unit)+1)
    yield (-c1+d)/(2*c2)
    yield (-c1-d)/(2*c2)


def terminal(y, z, p, q, tail, exceptional=False):
    # First two clocks y,z fixed; remaining old labels p,q (q=b if exceptional).
    F = quadratic(lambda t: gate(t, tail))
    check(peval(F, p), "last p")
    check(peval(F, q), "last q")
    L = hull([y, z, p, q])
    for T in terminal_roots(F):
        U = dot(m[1:], L)-T*dot(m, L)
        V = dot(m[2:], L)-T*dot(m[1:], L)
        check(U, "U")
        u = V/U

        def DT(g):
            return dot(D[1], g)-T*dot(D[0], g)

        check(DT(L), "penult fresh")
        check(DT(hull([y, z, q, u])), "penult p")
        B = hull([y, z, p, u])
        if not exceptional:
            check(DT(B), "penult q")
            continue
        # Exceptional with b penultimate: first three means and two
        # marked equations, then B(b) D_T(R) = (R(b)-v3) D_T(B).
        K = hull([y, z, q])
        d = -shift(K, q)
        A = [[m[j+r+1]-T*m[j+r] for j in range(5)]+[zero] for r in (0, 1)]
        C = [peval(B, q)*(D[1][j]-T*D[0][j])-DT(B)*q**j for j in range(5)]
        for x, label in ((p, "old"), (u, "fresh")):
            rows = [[t**j for j in range(5)]+[shift(K, t)] for t in (y, z, x)]
            check(det(A+rows+[C+[d*DT(B)]]), "penult b third "+label)


def exceptional(b, y, z, p):
    H = hull([b, y])
    # First row is old coordinate three, not the mean at live b.
    rows = [[-shift(H, t), -shift([zero]+H, t)] for t in (b, y, z)]
    check(det(rows[:2]), "pivot")
    tail = [det([r+[t**i] for t, r in zip((b, y, z), rows)]) for i in range(5)]
    terminal(y, z, p, b, tail, True)


minima = {}
H, A, V = old["H"], old["A"], old["V"]
M = old["m"]+[s.cancel(old["minor"](V[0], V[2], V[4]))]
N0 = [num(f.subs(y, 0)) for f in M[:3]]
Z0 = z**2-(b+4)*z+2*b
ratio(N0[0], b**4*z*(z-b)*Z0)
assert s.degree(N0[1], k) == s.degree(N0[2], k) == 1
E0 = s.resultant(s.resultant(N0[1], N0[2], k), Z0, z)
for Z in (1, A):
    coprime(E0, num(Z0.subs(z, Z)))
eq(M[1].subs({y: 0, z: b}), b**4*k*(b**3-6*b*b+12*b-4)/6)
coprime(num(old["d"]), num(old["r"]))
K0 = (X-b)*(X-b/3)
eq(mu(K0, b))
eq(-mu(K0, 0), b*b/3)
print("exceptional y=0: z=1,a excluded; z=b reduced to singleton support")

# The paired elimination identities hold before any z specialization.
N = [num(f) for f in M]
assert all(s.degree(n, k) == 1 for n in N)
Rs = [s.resultant(N[0], n, k) for n in N[1:]]
guard = b*b*(y-b)**3*(z-b)*(y-z)
d1 = y*y-(b+3)*y+b
d2 = -2*b*b*y+2*b*b-b*y*y+3*y**3-12*y*y
eq(s.resultant(d1, d2, y), -18*b*b)
F = [s.exquo(r, guard*d1, b, y, z) for r in Rs[:2]]
for i, f in enumerate(F):
    ratio(Rs[i+2], guard*d2*f)
for Z, degree, count in ((1, 18, 10), (A, 33, 19)):
    W = [num(f.subs(z, Z)) for f in F]
    for yy, bb in pairs(W, b, y, y*(y-1), degree, count, True):
        aa = 3+2*(bb-1)/(bb*bb-4*bb+2)
        zz, pp = (one, aa) if Z == 1 else (aa, one)
        exceptional(bb, yy, zz, pp)
    print("exceptional z =", Z, "degree", degree, "real roots", count)
print("exceptional: lower binary exponents", minima)
assert min(minima.values()) >= -49


def correctability(sites, g, Lg, y, j, determinant):
    return determinant([[h, l, (t-y)*t**j] for t, h, l in zip(sites, g, Lg)])


def regular(aa, yy, ap, index):
    bb = 2*aa-1 if ap else 4-aa
    tt = -2*(aa-1)*(3*aa-5)/(aa**3-7*aa*aa+10*aa-2) if ap else zero
    sites = (one, aa, bb)
    g = (one/2, 2*aa-1-aa*aa/2, 2*bb-1-bb*bb/2+tt*(aa-1))
    Lg = (g[0], g[1]+(aa-1)/2, g[2]+(bb-1-tt)/2+tt*g[1])
    c, d = [correctability(sites, g, Lg, yy, j, det) for j in (0, 1)]
    K = pmul([-yy, one], [d, -c])
    zz = sites[index]
    wy, wz = -shift(K, yy), -shift(K, zz)
    check(wy, "wy")
    check(zz-yy, "z-y")
    tail = [wy*zz**j-wz*yy**j for j in range(5)]
    p, q = [u for i, u in enumerate(sites) if i != index]
    terminal(yy, zz, p, q, tail)


minima = {}
den = a**3-7*a*a+10*a-2
bad = 4*a**3-24*a*a+39*a-17
f = a*a-4*a+2
coprime(f, bad)
coprime(f, den)
for B, T, Q in (
    (4-a, 0, X**2-4*X+2),
    (2*a-1, -2*(a-1)*(3*a-5)/den,
     X**2-2*(a-1)*(2*a-3)*X/(a-2)**2+2*(a-1)**2/((a-3)*(a-2))),
):
    sites = (1, a, B)
    g = (s.Rational(1, 2), -f/2, 2*B-1-B**2/2+T*(a-1))
    Lg = (g[0], g[1]+(a-1)/2, g[2]+(B-1-T)/2+T*g[1])
    if T != 0:
        eq(g[2], g[1]*bad/den)
    eq(g[0]*Lg[1]-g[1]*Lg[0], (a-1)/4)
    cond = num(mu(Q, y))
    cols = [(X-y)*X**j for j in range(3)]
    row = [correctability(sites, g, Lg, y, j, lambda r: s.Matrix(r).det())
           for j in range(3)]
    raw = num(s.Matrix([[mu(u, w) for u in cols] for w in (y, z)]+[row]).det())
    divided = s.exquo(raw, y**2*(y-z), y)
    excluded = (a-1)*(a-2)*(a-3)
    for i, Z in enumerate(sites):
        R = num(divided.subs(z, Z))
        if T == 0:
            E = s.Poly(s.resultant(cond, R, y), a).sqf_part().as_expr()
            P = s.Poly(s.cancel(E/s.gcd(E, excluded)), a)
            n = 0 if i == 0 else 6
            assert P.degree() == n
            terms = s.Poly(R, a, y, domain=s.QQ).clear_denoms(convert=True)[1].terms()
            count = 0
            for aa, yy in product(boxes(P, n), boxes(s.Poly(cond, y), 3)):
                if not sum(int(h)*aa**j*yy**l for (j, l), h in terms).contains0():
                    continue
                regular(aa, yy, False, i)
                count += 1
            assert count == (0 if i == 0 else 9)
        else:
            degree, count = (11, 7) if i == 0 else (20, 14)
            for aa, yy in pairs([cond, R], y, a, excluded*den*bad, degree, count):
                regular(aa, yy, True, i)
        print("regular b =", B, "z =", Z, "retained", count)
print("regular: lower binary exponents", minima)
assert min(minima.values()) >= -48

# With both first labels fresh the b=4-a case loses its old parameter.
minima = {}
B = 4-a
g = (s.Rational(1, 2), -f/2, -f/2)
Lg = (g[0], g[1]+(a-1)/2, g[2]+(B-1)/2)
row = [y-1, y-2, 2*(y-3)]
for j in range(3):
    c = correctability((1, a, B), g, Lg, y, j, lambda r: s.Matrix(r).det())
    eq(c, -(a-1)*(a-2)*(a-3)*row[j]/2)
raw = s.Matrix([[mu(u, t) for u in cols] for t in (y, z)]+[row]).det()
R = s.exquo(num(raw), y**2*(y-z), y)
cond = y**3-9*y**2+18*y-6
eq(cond, 3*mu(X**2-4*X+2, y))
Z = s.Poly(s.resultant(cond, R, y), z).sqf_part()
terms = s.Poly(R, y, z, domain=s.QQ).clear_denoms(convert=True)[1].terms()
count = 0
for yy, zz in product(boxes(s.Poly(cond, y), 3), boxes(Z, 6)):
    if not sum(int(h)*yy**i*zz**j for (i, j), h in terms).contains0():
        continue
    count += 1
    K = pmul([-yy, one], [yy-2, one-yy])
    wy, wz = -shift(K, yy), -shift(K, zz)
    check(wy, "wy")
    check(zz-yy, "z-y")
    tail = [wy*zz**j-wz*yy**j for j in range(5)]
    F = quadratic(lambda t: gate(t, tail))
    check(peval(F, one), "T=1")
    Y = hull([yy, zz, one])
    for T in terminal_roots(F):
        def DT(h):
            return dot(D[1], h)-T*dot(D[0], h)

        L = hull([yy, zz, one, 4-T])  # T=a or b
        U = dot(m[1:], L)-T*dot(m, L)
        V = dot(m[2:], L)-T*dot(m[1:], L)
        check(U, "T old, U")
        u = V/U
        check(DT(L), "penult fresh")
        check(DT(hull([yy, zz, one, u])), "penult 4-T")
        check(DT(hull([yy, zz, 4-T, u])), "T old, penult 1")
        L = hull([yy, zz, one, T])  # T fresh; c = ab
        check(dot(m, L), "T fresh, denominator")
        c = (4*dot(m[1:], L)-dot(m[2:], L))/dot(m, L)
        check(DT(pmul([c, -4*one, one], hull([yy, zz]))), "T fresh, penult 1")
        d, e = DT([zero]+Y), DT(Y)
        check(d*d-4*d*e+c*e*e, "penult a or b")
assert count == 9 and min(minima.values()) >= -19
print("regular b=4-a both fresh: 9 pairs, lower binary exponents", minima)
