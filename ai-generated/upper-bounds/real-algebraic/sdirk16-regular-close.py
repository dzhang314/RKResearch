"""Regular grouped SDIRK10 final exclusions. Python 3 + SymPy; integer intervals."""
from math import factorial, lcm, prod
from pathlib import Path
from runpy import run_path
import json

import sympy as s

if not __debug__:
    raise RuntimeError("Assertions are part of this certificate.")


class I:
    """Enclosure with integer endpoints, no implicit scaling."""
    __slots__ = ("l", "u")

    def __init__(self, l, u=None):
        self.l, self.u = l, l if u is None else u
        assert type(l) == type(self.u) == int and l <= self.u

    def __add__(self, v):
        if type(v) == int:
            return I(self.l+v, self.u+v)
        return I(self.l+v.l, self.u+v.u)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.u, -self.l)

    def __sub__(self, v):
        return self+-v

    def __rsub__(self, v):
        return -self+v

    def __mul__(self, v):
        if type(v) == int:
            return I(self.l*v, self.u*v) if v >= 0 else I(self.u*v, self.l*v)
        w = [self.l*v.l, self.l*v.u, self.u*v.l, self.u*v.u]
        return I(min(w), max(w))

    __rmul__ = __mul__

    def __pow__(self, n):
        return self*self**(n-1) if n else 1

    def __truediv__(self, d):
        assert type(d) == int and d
        return -self/(-d) if d < 0 else I(self.l//d, -(-self.u//d))


# Refine the same sealed root by repeatedly enclosing the fixed point.
head = run_path(str(Path(__file__).with_name("sdirk16-triple-port.py")))
head["main"]()
import witness as w
from witness import Ball
S = 1 << 1260


def moments():
    path = head["packet"] / "root.json"
    packet = json.loads(path.read_text())
    bits, unit = Ball.bits, Ball.unit
    Ball.bits, Ball.unit = 1356, S << 96
    original = box = w.replay_root(path)
    P = [[Ball(v << (Ball.bits-packet["bits"])) for v in row]
         for row in packet["preconditioner"]]
    J = w.matmul(P, w.jac(box))
    L = max(sum((u-v).bound() for u, v in zip(row, row0))
            for row, row0 in zip(J, w.eye(7, box[0])))
    assert L < Ball.unit >> 130
    for _ in range(11):
        mid = [Ball((x.lo+x.hi)//2) for x in box]
        rad = max((x-t).bound() for x, t in zip(box, mid))
        error = w.matvec(P, w.eq(*mid))
        r = L*rad//Ball.unit+1
        box = [Ball(t.lo-r, t.hi+r) for t in [x-v for x, v in zip(mid, error)]]
        assert all(old.lo <= x.lo <= x.hi <= old.hi for x, old in zip(box, original))
    _, v, t, h, G, _, _ = box
    p = w.hull([1-G*y for y in (v, t, h)])
    m = [w.integ(p, j)/G**j for j in range(7)]
    D = [[m[j+r+1]/(j+1)-m[j+r] for j in range(5)] for r in (0, 1)]

    def integer(x):
        return I(x.lo >> 96, -((-x.hi) >> 96))

    def cofactor(j, T):
        rows = [[m[k+r+1]-T*m[k+r] for k in range(5)] for r in (0, 1)]+D
        return (-1)**j*head["det"]([row[:j]+row[j+1:] for row in rows])

    phi = []
    for j in range(5):
        c, d, e = [cofactor(j, T) for T in (0, 1, -1)]
        phi.append([integer(x) for x in (c, (d-e)/2, (d+e)/2-c)])
    out = [integer(x) for x in m], [[integer(x) for x in r] for r in D], phi
    Ball.bits, Ball.unit = bits, unit
    return out


m, D, phi = moments()
X, a, y, z = s.symbols("X a y z")


def mu(f, t):
    return sum(c*t**(i+1)/(i+1) for (i,), c in s.Poly(f, X).terms())-f.subs(X, t)


b, den = 2*a-1, a**3-7*a*a+10*a-2
tap = -2*(a-1)*(3*a-5)/den
Q = X**2-2*(a-1)*(2*a-3)*X/(a-2)**2+2*(a-1)**2/((a-3)*(a-2))
C = s.cancel(3*(a-3)*(a-2)**2*mu(Q, y))
g = (s.Rational(1, 2), 2*a-1-a*a/2, 2*b-1-b*b/2+tap*(a-1))
Lg = (g[0], g[1]+(a-1)/2, g[2]+(b-1-tap)/2+tap*g[1])
cols = [(X-y)*X**j for j in range(3)]
row = [s.cancel(2*den/(a-1)**3*s.Matrix(
    [[h, v, p.subs(X, t)] for t, h, v in zip((1, a, b), g, Lg)]).det()) for p in cols]
raw = s.Matrix([[mu(p, t) for p in cols] for t in (y, z)]+[row]).det()
R = s.Poly(s.cancel(raw/y**2/(y-z)), a, y, z).clear_denoms(convert=True)[1].as_expr()
K = (X-y)*(row[1]-row[0]*X)
tail = [s.cancel(6*(mu(K, y)*z**j-mu(K, z)*y**j)/(y-z)) for j in range(5)]

# Verify structural hypotheses for division of the penultimate eliminants.
bad = 4*a**3-24*a*a+39*a-17
assert s.gcd(bad, s.discriminant(C, y)).is_number
assert s.gcd(bad, s.diff(bad, a)).is_number
assert s.rem(C.subs(y, b), bad, a) == s.rem(R.subs(y, b), bad, a) == 0
assert s.Poly(C, y).LC() == s.expand((a-3)*(a-2)**2)
assert C.subs(a, 3).expand() == 24*(y-1) and s.degree(R.subs(a, 3), y) <= 2
assert C.subs(a, 1).expand() == -2*y**3+6*y*y
assert s.diff(C, a).subs({a: 1, y: 0}) == R.subs({a: 1, y: 0}) == 0


# All univariate arrays use increasing powers. Bivariate arrays use [z][y].
def add(p, q, k=1):
    return [(p[i] if i < len(p) else 0)+(k*q[i] if i < len(q) else 0)
            for i in range(max(len(p), len(q)))]


def mul(p, q):
    v = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, u in enumerate(q):
            if x != 0 and u != 0:
                v[i+j] += x*u
    return v


def bmul(p, q):
    r = [[] for _ in range(len(p)+len(q)-1)]
    for i, u in enumerate(p):
        for j, v in enumerate(q):
            r[i+j] = add(r[i+j], mul(u, v))
    return r


def badd(p, q, k=1):
    assert len(p) == len(q)
    return [add(u, v, k) for u, v in zip(p, q)]


def formula(d):
    # Universal cubic-vs-degree-d resultant; no specialization divisions.
    r, h = s.symbols("r:4"), s.symbols("h:"+str(d+1))
    f = lambda co: sum(v*z**i for i, v in enumerate(co))
    expr = s.resultant(f(r), f(h), z)
    return [(i, int(v)) for i, v in s.Poly(expr, *r, *h).terms()]


terms = {d: formula(d) for d in (1, 2, 3, 5)}


def inner(r, h, d):
    assert len(r) == 4 and len(h) == d+1
    weights = {}
    for idx, c in terms[d]:
        key = tuple(i for i, n in enumerate(idx[4:]) for _ in range(n))
        v = [c]
        for p, n in zip(r, idx[:4]):
            for _ in range(n):
                v = mul(v, p)
        weights[key] = add(weights.get(key, []), v)
    cache, out = {}, []
    for (i, j, k), wgt in weights.items():
        if (i, j) not in cache:
            cache[i, j] = mul(h[i], h[j])
        out = add(out, mul(wgt, mul(cache[i, j], h[k])))
    return out


def outer(c, g, ny):
    # Pseudo-reduce modulo the cubic at a sample where its top coefficient
    # is nonzero. Restore the resultant for the *padded* y degree ny.
    assert c[3] and len(g) <= ny+1
    v = g+[0]*(ny+1-len(g))
    for _ in range(ny-2):
        t = v.pop()
        v = [x*c[3] for x in v]
        for j in range(3):
            v[j-3] -= c[j]*t
    w = c+v
    out = sum(h*prod(x**k for x, k in zip(w, idx) if k) for idx, h in terms[2])
    return out/c[3]**(2*(ny-2))


grid = 16


def specialize(f, dy, dz):
    terms = s.Poly(f, a, y, z, domain=s.ZZ).terms()

    def at(t):
        v = [[0]*(dy+1) for _ in range(dz+1)]
        for (i, j, k), c in terms:
            assert i <= 3
            v[k][j] += int(c)*t**i*grid**(3-i)
        return v

    return at


cubic, minor = specialize(C, 3, 0), specialize(R, 3, 3)
tails = [specialize(u, 5, 3) for u in tail]


def sample(t, last):
    # a=t/grid. Clear grid denominators uniformly within each equation.
    labels = [grid, t, 2*t-grid]
    c, r, vec = cubic(t)[0], minor(t), [fn(t) for fn in tails]

    def project(weights):
        return [[sum(v*q[j][i] for v, q in zip(weights, vec))
                 for i in range(6)] for j in range(4)]

    def marked(labels, weights):
        # Apply weights to the hull of labels and y,z as a polynomial in y,z.
        p = [1]
        for x in labels:
            p = mul(p, [-x, grid])
        assert len(weights) >= len(p)+2
        u, v, w = [sum(x*h for x, h in zip(p, weights[i:])) for i in range(3)]
        return [[w, -v], [-v, u]]

    def res(h, d, dy, scale=1):
        if scale != 1:
            h = [[x/scale for x in row] for row in h]
        return outer(c, inner(r, h, d), 3*(d+dy))

    U, V = marked(labels, m), marked(labels, m[1:])
    if last == 3:
        f0, f1, f2 = [project(column) for column in zip(*phi)]
        f = badd(bmul(U, badd(bmul(U, f0), bmul(V, f1))), bmul(V, bmul(V, f2)))
        results = [res(f, 5, 7, S*S)]
        for i in range(3):
            rem = labels[:i]+labels[i+1:]
            u, v = [marked(rem, w) for w in D]
            results.append(res(badd(bmul(U, v), bmul(V, u), -1), 2, 2, S))
        return results
    T = labels[last]
    rem = labels[:last]+labels[last+1:]
    f = project([u*grid**2+v*grid*T+w*T*T for u, v, w in phi])
    DT = [grid*v-T*u for u, v in zip(*D)]
    results = [res(f, 3, 5), res(marked(rem, DT), 1, 1)]
    for x in rem:
        u, v = marked([x], DT), marked([x], DT[1:])
        results.append(res(badd(bmul(U, v), bmul(V, u), -1), 2, 2, S))
    return results


def interpolate(xs, ys):
    # Lagrange interpolation, then t=grid*a.
    n, p = len(xs), [1]
    for x in xs:
        p = mul(p, [-x, 1])
    den = [prod(x-y for y in xs if x != y) for x in xs]
    common = lcm(*den)
    v = [0]*n
    for x, h, d in zip(xs, ys, den):
        q = [0]*n
        q[-1] = p[-1]
        for j in range(n-2, -1, -1):
            q[j] = p[j+1]+x*q[j+1]
        assert -x*q[0] == p[0]
        v = add(v, q, h*(common//d))
    return [(x*grid**j)/common for j, x in enumerate(v)]


def remove(p):
    d = mul(mul([-3, 1], [1, -2, 1]), [-17, 39, -24, 4])
    q = []
    for i in range(len(p)-6):
        q.append((p[i]-sum(q[i-k]*d[k] for k in range(1, min(6, i)+1)))/d[0])
    assert all((x-y).l <= 0 <= (x-y).u for x, y in zip(p, mul(q, d)))
    return q


def split(row):
    l, r = [row[0]], [row[-1]]
    while len(row) > 1:
        row = [I((x.l+y.l)//2, (x.u+y.u+1)//2) for x, y in zip(row, row[1:])]
        l.append(row[0])
        r.append(row[-1])
    return l, list(reversed(r))


def one_sign(p):
    return all(x.l > 0 for x in p) or all(x.u < 0 for x in p)


def separate(p, q):
    def controls(v, sign):
        n = len(v)-1
        out = [x*(sign**j*factorial(j)*factorial(n-j)) for j, x in enumerate(v)]
        scale = 1 << max(0, max(x.l.bit_length() for x in out)-1700)
        return [x/scale for x in out]

    deepest = 0
    for sign in (1, -1):
        stack = [(controls(p, sign), controls(q, sign), 0)]
        while stack:
            l, r, depth = stack.pop()
            deepest = max(deepest, depth)
            if not (one_sign(l) or one_sign(r)):
                assert depth < 64
                stack.extend((u, v, depth+1) for u, v in zip(split(l), split(r)))
    return deepest


for last, degrees in enumerate(((126, 45, 81, 81), (144, 45, 90, 90),
                                (144, 45, 90, 90), (216, 90, 90, 90))):
    xs = sorted((x for x in range(-111, 111) if x not in (grid, 2*grid, 3*grid)),
                key=abs)[:max(degrees)+1]
    values = [sample(t, last) for t in xs]
    f, *rest = [interpolate(xs[:n+1], v[:n+1]) for v, n in zip(zip(*values), degrees)]
    depths = []
    for j, h in enumerate(rest):
        q = remove(h) if last != 3 and j == 0 else remove(remove(h))
        depths.append(separate(f, q))
    print("last", ("1", "a", "b", "fresh")[last], "subdivision depths", depths)
