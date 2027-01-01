"""Exact replay of the smoothed midpoint stability coefficients."""
from fractions import Fraction as Q
from math import factorial
from math import prod


def branch(k):
    u0, u1 = [Q(1)], [Q(1), Q(1, k)]
    for _ in range(k):
        u0, u1 = u1, [
            (u0[j] if j < len(u0) else 0) +
            (Q(2, k) * u1[j-1] if j else 0)
            for j in range(len(u1)+1)
        ]
        if len(u1) == k+2:
            break
    # u0 = u_k, u1 = u_(k+1); obtain u_(k-1) by recurrence
    return [((u0[n] if n < len(u0) else 0) +
             u1[n] - Q(1, k)*(u0[n-1] if n else 0))/2
            for n in range(k+2)]


def main():
    count = 0
    for k in range(2, 202, 2):
        R = branch(k)
        assert len(R) == k+2
        for j in range(k//2+1):
            p = prod(1-Q(4*l*l, k*k) for l in range(j))
            for n, c in [(2*j, p), (2*j+1, p*(1-Q(j*(2*j-1), k*k)))]:
                assert R[n]*factorial(n) == c
                assert 0 <= c <= 1
                count += 1
    print(f"{count} exact coefficient identities and bounds verified")


if __name__ == "__main__":
    main()
