"""Exact algebra replay for the true six-stage leaf-six gate."""
from fractions import Fraction as Q
from itertools import count
import sympy as S

leaf = ()
size = lambda t: 1 + sum(map(size, t))
def fac(t):
    from math import prod
    return size(t) * prod(map(fac, t))

def tree(*children):
    return tuple(sorted(children))

def bush(k):
    return (leaf,) * k

def append(v):
    return {(t,): a for t, a in v.items()}

def clock(v):
    return {tree(*t, leaf): a for t, a in v.items()}

def clockn(v, n):
    for _ in range(n):
        v = clock(v)
    return v

e = {tree(bush(1)): Q(1), bush(2): Q(-1, 2)}
f = {tree(bush(2)): Q(1), bush(3): Q(-1, 3)}
g = append(e)
u = {tree(bush(3)): Q(1), bush(4): Q(-1, 4)}
e2 = {tree(bush(1), bush(1)): Q(1),
      tree(bush(1), leaf, leaf): Q(-1), bush(4): Q(1, 4)}
def nominal(t, j=0):
    n = size(t)
    return Q(n, fac(t) * (n + j))

for expr, m, top in [(e, 3, 3), (f, 4, 2), (g, 4, 2),
                     (u, 5, 1), (e2, 5, 1),
                     (append(g), 5, 1), (append(clock(e)), 5, 1)]:
    assert all(size(t) == m for t in expr)
    for j in range(top + 1):
        v = clockn(expr, j)
        assert sum(a * nominal(t) for t, a in v.items()) == 0
        if m + j == 6:
            assert all(leaf in t and size(t) == 6 for t in v)

# Independently generate every rooted tree through four by leaf grafts.
def graft(t):
    yield tree(*t, leaf)
    for i, c in enumerate(t):
        for cg in graft(c):
            yield tree(*(t[:i] + (cg,) + t[i + 1:]))
levels = [{leaf}]
for _ in range(3):
    levels.append({t for s in levels[-1] for t in graft(s)})
assert list(map(len, levels)) == [1, 1, 2, 4]
for level in levels:
    for t in level:
        assert nominal((t,)) == nominal(t) - nominal(t, 1)
        assert nominal((t,), 1) == (nominal(t) - nominal(t, 2)) / 2

X, x, y, a, h, alpha, B, C, d, f0, coeff = S.symbols(
    "X x y a h alpha B C d f0 coeff")

def zero(z):
    assert S.cancel(z) == 0, S.factor(z)

# Leading interpolation coefficients and the null-vector, on a translated
# family of five distinct nodes; the general proof uses Lagrange symbolically.
nodes = [a + i*h for i in (0, 1, 4, 6, 10)]
H = S.prod(X-t for t in nodes)
for j in range(6):
    s = sum(t**j / S.prod(t - s for s in nodes if s != t) for t in nodes)
    zero(s - (1 if j == 4 else sum(nodes) if j == 5 else 0))
Gram = S.Matrix(3, 3, lambda i, j: S.Rational(1, i + j + 2))
assert all(Gram[:k, :k].det() > 0 for k in (1, 2, 3))

# Grouped pair square and last-two live cancellation.
zero((B*d**2 + C*f0**2).subs(f0, -B*d/C) - B*(B+C)*d**2/C)
zero((1-x) - (1-x**2)/2 - (1-x)**2/2)

# Chronological raw 3; the two dead raw helpers are not replaced by clocks.
early_e = -a*a/2
zero(x*x/(2*a) * early_e - (-a*x*x/4))
ellq5 = y*y*(3*x-2*y)/(2*x)
zero(2*x*x*y*y - 2*x*x*ellq5 - y**4 + y*y*(x-y)**2)
zero(S.diff(X**2*(X-1)**2*(2*X-1)/10, X)
     - X*(X-1)*(X*X-X+S.Rational(1,5)))
print("True rooted leaf six gates, D(1)/D(2), signed group algebra, and two-helper square verified.")
