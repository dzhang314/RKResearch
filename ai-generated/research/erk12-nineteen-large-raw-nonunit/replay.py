"""Complete, deterministic fixed Lobatto factor and moment gates."""

from itertools import combinations
from math import isqrt, prod

D = (-1, 20, -120, 300, -330, 132)


def split(p, expected):
    assert all(p % d for d in range(2, isqrt(p) + 1))
    assert D[-1] % p
    roots = tuple(x for x in range(p)
                  if sum(a * pow(x, i, p) for i, a in enumerate(D)) % p == 0)
    assert roots == expected and 0 not in roots and 1 not in roots
    assert all((j * pow(j, -1, p)) % p == 1 for j in range(1, 7))
    return roots


def integral(power, roots, endpoint, p):
    c = [0] * power + [1]
    for root in roots:
        new = [0] * (len(c) + 1)
        for i, a in enumerate(c):
            new[i] -= root*a
            new[i+1] += a
        c = new
    return sum(a*pow(endpoint, i+1, p)*pow(i+1, -1, p)
               for i, a in enumerate(c)) % p


p = 181
rs = split(p, (52, 81, 91, 101, 130))
gate = [integral(1, f, x, p)
        for k in range(5) for f in combinations((0, *rs), k) for x in rs]
assert len(gate) == 285 and all(gate) and prod(gate) % p == 141
print("Split 181: 285 fixed first primitives, including selected endpoints; product 141.")

p = 43
rs = split(p, (2, 9, 22, 35, 42))
gate = []
for k in range(3):
    for f in combinations((0, *rs), k):
        for x in rs:
            m1, m2, m3 = (integral(j, f, x, p) for j in (1, 2, 3))
            gate.append((m1*m3-m2*m2) % p)
assert len(gate) == 110 and all(gate) and prod(gate) % p == 20
print("Split 43: 110 fixed two-moment determinants; product 20.")
