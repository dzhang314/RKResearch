"""The only remaining grouped SDIRK10 chronology. Run Python 3 + SymPy."""
from itertools import product
from math import factorial
from pathlib import Path
from runpy import run_path

import sympy as s

if not __debug__:
    raise RuntimeError("Assertions are part of this certificate.")

prior = run_path(str(Path(__file__).with_name("sdirk16-old-second.py")))
from witness import Ball, dot, hull, peval
X, b, y, z, one, zero, m, gate, quadratic, mu, num = (
    prior[k] for k in "X b y z one zero m gate quadratic mu num".split())
x = s.Symbol("x")
guard = b*b*(y-b)**3*(z-b)*(y-z)
F = [s.exquo(p, guard*prior["d1"], b, y, z) for p in prior["Rs"][:2]]
F = [s.Poly(p, b, y, z, domain=s.QQ).clear_denoms(convert=True)[1].as_expr() for p in F]
D = b*b-4*b+2
a = 3+2*(b-1)/D
r0 = b**3-6*b*b+12*b-4
d = -(b**3-9*b*b+18*b-6)/3
H, Q = (X-b)*(X-y), (X-b)*(X-r0/b**2)
K = H*(X-z)
u = -mu(Q, y)
pi = lambda t: mu(H, t)*mu(X*H, y)-mu(H, y)*mu(X*H, t)
assert s.cancel(pi(b)+b*b*y*y*(y-b)**3/24) == 0
v = s.cancel((b-y)*pi(z)*d/((z-y)*pi(b)))
assert s.cancel(mu(K, b)+b*b*(b*b-2*b*(y+z)+6*y*z)/12) == 0


def determinant(A):
    if len(A) == 1:
        return A[0][0]
    return sum((-1)**j*w*determinant([r[:j]+r[j+1:] for r in A[1:]])
               for j, w in enumerate(A[0]) if w)


rows = [[p.subs(X, y), p.subs(X, z), mu(p, b), mu(p, y), -mu(p, x)]
        for p in (X-b, H, K)]
rows += [[0, 0, (x-b)*d, (x-y)*u, 0],
         [u-d, v-d, (1-b)*d, -(y-1)*d, (x-1)*d]]
scales = [2, 6, 12, 3*b*b, 3*b*b*(y-b)**2]
poly = lambda f: s.Poly(f, b, y, z, x, domain=s.ZZ)
G = determinant([[poly(s.cancel(c*w)) for w in row] for c, row in zip(scales, rows)])
G = G.exquo(poly((z-b)*(x-b)*(x-y)*b**2*(b-y)**2))
assert G.degree_list() == (10, 6, 2, 3)


def project(f, g):
    """Integer interpolation of Res_y at b=20,...; allow a fixed overall sign."""
    f, g = [s.Poly(p, y, b, domain=s.ZZ) for p in (f, g)]
    n = f.degree(y)*g.degree(b)+g.degree(y)*f.degree(b)

    def samples(p):
        rows = [[0]*(p.degree(b)+1) for _ in range(p.degree(y)+1)]
        for (i, j), c in p.terms():
            rows[i][j] = int(c)
        for t in range(20, 21+n):
            powers = [t**j for j in range(p.degree(b)+1)]
            co = [sum(c*w for c, w in zip(row, powers)) for row in reversed(rows)]
            assert co[0]
            yield s.Poly.from_list(co, y, domain=s.ZZ)

    vals = [int(u.resultant(v)) for u, v in zip(samples(f), samples(g))]
    col = []
    while vals:
        col.append(vals[0])
        vals = [v-u for u, v in zip(vals, vals[1:])]
    co = [col[-1]]
    for i in range(n, 0, -1):
        assert all(c % i == 0 for c in co)
        co = [c//i for c in co]
        co = [col[i-1]-(19+i)*co[0]]+[u-(19+i)*v for u, v in zip(co, co[1:])]+[co[-1]]
    return s.Poly.from_list(co[::-1], b, domain=s.ZZ).primitive()[1]


E = s.exquo(s.resultant(*F, z), y**4*(y-b)**4, b, y)
L = s.exquo(s.subresultants(*F, z)[-2], 3*y*y*(y-b)**2, b, y, z)
assert s.degree(L, z) == 1
L = s.Poly(L, z, domain=s.ZZ[b, y])
candidates = s.Poly(1, b)
for site in (1, a):
    N, W = s.cancel(site).as_numer_denom()
    p = sum(s.Poly(c, b, y, z)*s.Poly(N, b, y, z)**j*s.Poly(W, b, y, z)**(3-j)
            for j, c in enumerate(reversed(s.Poly(G.as_expr(), x).all_coeffs())))
    r = s.Poly(p.as_expr(), z, domain=s.ZZ[b, y]).prem(L).as_expr()
    R = project(E, r)
    assert R.degree() == (602 if site == 1 else 672)
    candidates = candidates.lcm(R.sqf_part())
third_b = [num(p.subs(z, b*(2*y-b)/(2*(3*y-b)))) for p in F]
candidates = candidates.lcm(s.Poly(s.resultant(*third_b, y), b).sqf_part())
candidates = candidates.exquo(candidates.gcd(s.Poly(b*D*(3*d), b)))
assert candidates.degree() == 181
print("Projected b degree after square-free union:", candidates.degree())


def bisect(row):
    left, right = [row[0]], [row[-1]]
    while len(row) > 1:
        row = [Ball((u.lo+v.lo)//2, (u.hi+v.hi+1)//2) for u, v in zip(row, row[1:])]
        left.append(row[0])
        right.append(row[-1])
    return left, right[::-1]


def roots(co, depth=45):
    """Cover all real roots; powers increasing, both signed half-lines."""
    n = len(co)-1
    for sign in (1, -1):
        cc = [v*(sign**j*factorial(j)*factorial(n-j)) for j, v in enumerate(co)]
        stack = [(cc, 0, 0)]
        while stack:
            row, k, dep = stack.pop()
            if all(x.lo > 0 for x in row) or all(x.hi < 0 for x in row):
                continue
            if dep == depth:
                t = Ball(k*(Ball.unit >> dep), (k+1)*(Ball.unit >> dep))
                yield sign*t/(1-t)
            else:
                stack.extend((r, 2*k+j, dep+1) for j, r in enumerate(bisect(row)))


# Coefficients at the real b's. Divide only away from the actual clocks,
# discarding vanishing leading coefficients on the specified fiber.
Z = s.Poly(s.resultant(*F, y), b, z).sqf_part().as_expr()
Z0 = s.rem(s.resultant(*[s.exquo(s.rem(p, r0, b), y, y) for p in F], y), r0, b)


def univariate(f, var, divisor=None):
    p = s.Poly(f, var)

    def reduced(u):
        return s.Poly(u if divisor is None else s.rem(u, divisor, b), b, domain=s.QQ)

    if divisor is not None:
        assert any(not reduced(u).is_zero for u in p.all_coeffs())
        for t in ([0, b] if var == y else [b]):
            while reduced(p.eval(t)).is_zero:
                p = p.quo(s.Poly(var-t, var))
    co = [reduced(u) for u in reversed(p.all_coeffs())]
    while co[-1].is_zero:
        co.pop()
    co = [p.clear_denoms(convert=True) for p in co]
    vals = [(int(n), [Ball.fromval(int(v)) for v in reversed(p.all_coeffs())])
            for n, p in co]
    return lambda t: [peval(row, t)/n for n, row in vals]


# The terminal row after dividing the Vandermonde, with all divisions symbolic.
tail = []
for j in range(5):
    M = s.Matrix([[-mu(H, t), -mu(X*H, t), t**j] for t in (b, y, z)])
    p = s.exquo(s.expand(24*M.det()), (z-b)*(z-y)*(y-b), b, y, z)
    assert s.Poly(p, b, y, z).domain == s.ZZ
    tail.append(s.lambdify([b, y, z], s.factor(p), modules="math"))
phi = [quadratic(lambda T: gate(T, [one if i == j else zero for i in range(5)]))
       for j in range(5)]


def exclude(bb, py, pz, last=None):
    aa = 3+2*(bb-1)/(bb*bb-4*bb+2)
    count = 0
    for yy, zz in product(roots(py(bb)), roots(pz(bb))):
        vec = [fun(bb, yy, zz) for fun in tail]
        c, e, f = [dot(vec, col) for col in zip(*phi)]
        if last is None:
            h = hull([yy, zz, one, aa, bb])
            U, V = dot(m, h), dot(m[1:], h)
            assert not (c*U*U+e*U*V+f*V*V).contains0()
        for T in ((one, aa, bb) if last is None else (one if last == 1 else aa,)):
            assert not (c+e*T+f*T*T).contains0()
        count += 1
    return count


pairs = nroots = 0
for p, _ in s.factor_list(candidates)[1]:
    intervals = p.intervals(eps=s.Rational(1, 2**310))
    if not intervals:
        continue
    divisor = p.as_expr()
    py = univariate(E, y, divisor)
    pz = univariate(Z0 if divisor == r0 else Z, z, divisor)
    for (lo, hi), mult in intervals:
        assert mult == 1
        bb = Ball(int(s.floor(lo*Ball.unit)), int(s.ceiling(hi*Ball.unit)))
        nroots += 1
        pairs += exclude(bb, py, pz)
assert nroots == 59
print("Old third site: real b roots", nroots, "Cartesian boxes", pairs)


def final_gate(T):
    N, W = s.cancel(T).as_numer_denom()
    coeff = [zero]*9
    for j, row in enumerate(phi):
        for k, v in enumerate(row):
            for (i,), c in s.Poly(b**j*N**k*W**(2-k), b).terms():
                coeff[i] += int(c)*v
    while coeff[-1].lo == coeff[-1].hi == 0:
        coeff.pop()
    return coeff


py, pz = univariate(E, y), univariate(Z, z)
for T in (1, a):
    cases = list(roots(final_gate(T), depth=116))
    pairs = sum(exclude(bb, py, pz, T) for bb in cases)
    print("Last", "1" if T == 1 else "a", "b boxes", len(cases), "Cartesian boxes", pairs)
