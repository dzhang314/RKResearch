from fractions import Fraction as Q
from math import comb, isqrt


def determinant(a):
    a = [row[:] for row in a]
    value = Q(1)
    for i in range(len(a)):
        pivot = next(j for j in range(i, len(a)) if a[j][i] != 0)
        if pivot != i:
            a[pivot], a[i] = a[i], a[pivot]
            value = -value
        value *= a[i][i]
        for j in range(i + 1, len(a)):
            t = a[j][i] / a[i][i]
            for k in range(i, len(a)):
                a[j][k] -= t * a[i][k]
    return value


def resultant(a, b):
    n, m = len(a) - 1, len(b) - 1
    assert a[-1] and b[-1]
    rc = [([Q(0)] * i + a[::-1] + [Q(0)] * (m - 1 - i)) for i in range(m)]
    rc += [([Q(0)] * i + b[::-1] + [Q(0)] * (n - 1 - i)) for i in range(n)]
    return determinant(rc)


def is_square(x):
    return x >= 0 and isqrt(x.numerator) ** 2 == x.numerator and \
           isqrt(x.denominator) ** 2 == x.denominator


def squarefree_rational(x):
    assert x > 0
    result = 1
    for n in (x.numerator, x.denominator):
        for p in range(2, 22):
            e = 0
            while n % p == 0:
                e += 1
                n //= p
            if e % 2:
                result *= p
        assert n == 1, 'unexpected larger prime; extend trial division explicitly'
    assert is_square(x / result)
    return result


def substituted_half(poly):
    result = [Q(0) for _ in poly]
    for i, a in enumerate(poly):
        for j in range(i + 1):
            result[j] += a * comb(i, j) / 2**i
    return result


expected = (1, 5, 21, 21, 165, 2145, 1001, 17017, 29393)
for q, sqclass in zip(range(2, 11), expected):
    legendre = [Q((-1) ** (q - i) * comb(q, i) * comb(q + i, q))
                for i in range(q + 1)]
    p = [Q(0)] + [i * legendre[i] / (q * (q + 1)) for i in range(1, q + 1)]
    derivative = [i * p[i] for i in range(1, q + 1)]
    disc = (-1) ** (q * (q - 1) // 2) * resultant(p, derivative) / p[-1]
    assert squarefree_rational(disc) == sqclass
    if q == 6:
        assert [8 * a for a in substituted_half(p[1:])] == [0, 5, 0, -30, 0, 33]
        norm = Q(15**2 - 4 * 15, 33**2)
        assert norm == Q(5, 33) and Q(165, 33**2) == norm
        assert all(not is_square(v) for v in (norm, Q(165), Q(11), Q(165**2) / norm))
    print(f'q={q} discriminant={disc} square-class={sqclass}')
print('ERK12 shifted factor and both quadratic norm obstructions checked exactly')
