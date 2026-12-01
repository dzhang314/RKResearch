from itertools import combinations
from math import prod

p = 181
D = (-1, 20, -120, 300, -330, 132)
roots = (52, 81, 91, 101, 130)
F_roots = (0,) + roots


def mul(a, b):
    return tuple(sum(a[i] * b[k-i] for i in range(len(a))
                     if 0 <= k-i < len(b))
                 for k in range(len(a)+len(b)-1))


def hull(rs):
    a = (1,)
    for r in rs:
        a = mul(a, (-r, 1))
    return a


def scaled_I(a, x, j):
    assert all(60 % (i+j+1) == 0 for i in range(len(a)))
    return sum(t * pow(x, i+j+1, p) * (60 // (i+j+1))
               for i, t in enumerate(a)) % p


def product(v):
    return prod(v) % p


assert all(p % k for k in range(2, 14))  # sqrt(181) < 14
assert 132 % p and 60 % p
assert [a % p for a in D] == [(132*c) % p for c in hull(roots)]
assert len(set(roots)) == 5 and 0 not in roots and 1 not in roots

gate0 = [(10*t*t-12*x*t+3*x*x) % p for x in roots for t in F_roots]
gate1 = [scaled_I(hull(s), x, 1) for x in roots+(1,) for k in range(3)
         for s in combinations(F_roots, k) if x not in s]
gate2 = []
for x in roots:
    for rho in roots:
        for delta in F_roots:
            if delta == rho:
                continue
            G = hull((rho, delta))
            a, b, c = (scaled_I(G, x, j) for j in (1,2,3))
            gate2.append((a*c-b*b) % p)

assert [(len(g), product(g)) for g in (gate0,gate1,gate2)] == [
    (30, 76), (102, 52), (125, 71)]
print("EXACT: 30 quadratic, 102 fixed-factor and 125 mixed-moment gates; products 76, 52, 71 modulo 181")
