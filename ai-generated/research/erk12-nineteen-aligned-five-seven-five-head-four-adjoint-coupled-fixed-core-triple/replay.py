"""Exact first-four fixed omitted-clock gates, with all embeddings."""
from fractions import Fraction
from math import isqrt, prod

PRIME = 479
XI = [64, 163, 240, 317, 416]
D = [-1, 20, -120, 300, -330, 132]


def eval_poly(q, x):
    return sum(v * x ** i for i, v in enumerate(q))


def red(q):
    q = Fraction(q)
    assert q.denominator % PRIME
    return q.numerator * pow(q.denominator, -1, PRIME) % PRIME


def main():
    assert all(PRIME % p for p in range(2, isqrt(PRIME) + 1))
    assert 132 % PRIME and len(set(XI + [0, 1])) == 7
    assert all(eval_poly(D, x) % PRIME == 0 for x in XI)
    derivative = [i * v for i, v in enumerate(D)][1:]
    assert all(eval_poly(derivative, x) % PRIME for x in XI)
    a_values, gt_values, fixed, special = [], [], [], []
    for p in XI:
        t = Fraction(p, 2)
        roots = [z for z in XI if z != p]
        G = lambda x: prod(x - z for z in roots)
        gp, gt = G(p), G(t)
        a = gp + 4 * gt
        b = gp * t + 4 * gt * p
        a_values.append(red(a))
        gt_values.append(red(gt))
        fixed.extend(red(b - a * z) for z in roots)
        special.extend(red(b - a * z) for z in [0, 1, p, t])
    for entries, count, expected in [
            (a_values, 5, 426), (gt_values, 5, 24),
            (fixed, 20, 179), (special, 20, 403)]:
        assert len(entries) == count and all(entries)
        assert prod(entries) % PRIME == expected
    print("5+5+20+20 fixed first-four gates; products 426,24,179,403 mod 479")


if __name__ == "__main__":
    main()
