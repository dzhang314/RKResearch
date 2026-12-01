"""Exact fixed cardinal primitive test for late constant-R quartet."""
from fractions import Fraction
from math import isqrt, prod

PRIME = 181
XI = [52, 81, 91, 101, 130]
F = [0, -1, 20, -120, 300, -330, 132]


def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            out[i + j] += u * v
    return out


def value(q, x):
    return sum(v * x ** i for i, v in enumerate(q))


def integral(q, x):
    return sum(Fraction(v, i + 1) * x ** (i + 1)
               for i, v in enumerate(q))


def main():
    assert all(PRIME % k for k in range(2, isqrt(PRIME) + 1))
    assert 132 % PRIME and 420 % PRIME and 42 % PRIME
    assert len(set(XI + [0, 1])) == 7
    D = F[1:]
    assert all(value(D, x) % PRIME == 0 for x in XI)
    gates = []
    for x in XI:
        L = [0, -1, 1]
        for a in XI:
            if a != x:
                L = mul(L, [-a, 1])
        value_at_x = value(L, x)
        assert value_at_x % PRIME != 0
        w = integral(L, 1) / value_at_x
        jf = integral(F, x)
        assert (42 * jf).denominator == 1 and (42 * jf).numerator % PRIME
        reduced = 42 * w * jf * (1 - 42 * (1 - x)) - integral(L, x) / value_at_x
        gate = 420 * value_at_x * reduced
        assert gate.denominator == 1
        gates.append(gate.numerator % PRIME)
    assert gates == [117, 68, 131, 8, 30] and prod(gates) % PRIME == 70
    print("5 fixed cardinal-terminal gates; scaled product 70 mod 181")


if __name__ == "__main__":
    main()
