"""Exact scalar eliminations, using only rational arithmetic."""
from fractions import Fraction as Q


def add(*xs):
    n = max(map(len, xs), default=0)
    z = [sum(p[i] for p in xs if i < len(p)) for i in range(n)]
    while z and z[-1] == 0:
        z.pop()
    return z


def scaled(a, p):
    return add([a * c for c in p])


def mul(a, b):
    out = [Q(0)] * (len(a) + len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return add(out)


def integral(p):
    return add([Q(0)] + [Q(x, j+1) for j,x in enumerate(p)])


def at(p, x):
    return sum(v*x**i for i,v in enumerate(p))


X = [0, 1]
unit = [1]
s = [-1, 1]
d0, d1 = [1, Q(-3, 2)], [0, Q(-3, 4), 1]
assert all(at(integral(mul(X, d)), 1) == 0 for d in (d0, d1))
a0, a1 = [integral(mul(mul(X, s), d)) for d in (d0, d1)]
b0, b1 = [integral(mul(mul(mul(X, X), s), d)) for d in (d0, d1)]
resultant = add(mul(a1, b0), scaled(-1, mul(a0, b1)))
quartic = [150, -420, 435, -200, 36]
assert scaled(14400, resultant) == mul([0]*6 + [1], quartic)
p = add(scaled(6, mul(s, s)), scaled(Q(-14, 3), s))
q = add(scaled(3, s), [-1])
assert add(mul(p, p), mul(q, q), scaled(Q(182, 9), mul(s, s))) == quartic
# A double nonzero root of J(XD)/X^2 at its first nonzero clock
# forces t=2. At that parameter the only nonzero root is 1, where D=0.
dbl = add(d0, scaled(2, d1))
assert at(dbl, 1) == 0
assert integral(mul(X, dbl)) == scaled(Q(1, 2), mul(mul(X, X), mul(s, s)))
print('Three-layer clean moments: exact resultant z^6 P(z)/14400.')
print('P(z) is strictly positive: the verified three-square identity has no common zero.')
print('The unique double first-clock case has J(XD) = X^2 (X-1)^2 / 2.')
