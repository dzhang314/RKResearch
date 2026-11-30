from fractions import Fraction as Q
from math import isqrt


def at(poly, x, prime=None):
    out = 0
    for c in reversed(poly):
        out = out*x + c
        if prime is not None:
            out %= prime
    return out


J5 = [-6, 105, -560, 1260, -1260, 462]
assert all(sum(Q(c, i+j+2) for i, c in enumerate(J5)) == 0 for j in range(5))
assert at(J5, 0) == -6 and at(J5, 1) == 1

prime = 1489
assert all(prime % d for d in range(2, isqrt(prime)+1))
roots = [z for z in range(prime) if at(J5, z, prime) == 0]
assert roots == [196, 419, 1015, 1163, 1406] and J5[-1] % prime != 0
inverse12 = pow(12, -1, prime)
assert inverse12 == 1365 and (462 * 12) % prime != 0

count, product = 0, 1
for a in roots:
    for b in roots:
        if not a < b:
            continue
        for z in roots:
            if z in (a, b):
                continue
            # J[Y(Y-a)(Y-b)](z), with the common denominator 12.
            value = (z*z * (3*z*z - 4*(a+b)*z + 6*a*b) * inverse12) % prime
            assert value
            count += 1
            product = product*value % prime
assert (count, product) == (30, 908)
print("Exact right-Radau moments; five split roots; 30 omitted primitives, product 908 mod 1489.")
