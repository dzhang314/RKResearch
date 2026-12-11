from itertools import combinations
from math import isqrt, prod

p = 491
assert all(p % d for d in range(2, isqrt(p) + 1))

def D(x):
    return 132*x**5 - 330*x**4 + 300*x**3 - 120*x*x + 20*x - 1

def D_derivative(x):
    return 660*x**4 - 1320*x**3 + 900*x*x - 240*x + 20

roots = tuple(x for x in range(p) if D(x) % p == 0)
assert roots == (45, 232, 246, 260, 447)
assert all(D_derivative(x) % p for x in roots)
assert 132 % p and D(0) % p
roots = (0,) + roots
print("X D5 splits into six simple roots modulo 491:", *roots)

seen = set()
inv2 = pow(2, -1, p)
for choice in combinations(roots, 3):
    def cubic(x):
        return prod(x - root for root in choice)

    for host in roots:
        if host in choice:
            continue
        half = (1 + host) * inv2 % p
        value = (cubic(host) + 4*cubic(half)) % p
        assert value, (choice, host, half)
        seen.add((choice, host))

assert len(seen) == 60
print("60 fixed-cubic / complementary-host tests: every resonance residual is nonzero")
