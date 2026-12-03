#!/usr/bin/env python3
"""Paid Jacobi endpoint and exact moment nondegeneracy."""
from flint import fmpq, fmpq_mat, fmpq_poly, fmpz


def paid(value):
    assert value != 0
    for n in (value.numerator, value.denominator):
        assert all(p <= 16 for p, _ in abs(fmpz(n)).factor())


def main():
    X = fmpq_poly([0, 1])
    beta = X*(1-X)
    f = beta**8
    for _ in range(7):
        f = f.derivative()
    J, rem = divmod(f, beta)
    assert rem.is_zero() and J.degree() == 7
    paid(J[7])
    J /= J[7]
    assert J(0) == -fmpq(1, 1430)
    assert J(1) == fmpq(1, 1430)
    assert all((beta * J * X**k).integral()(1) == 0 for k in range(7))
    for a in J:
        assert all(p <= 16 for p, _ in fmpz(a.denominator).factor())
    mass = ((1-X)*J).integral()(1) / J(0)
    assert mass == fmpq(1, 72)
    paid(mass)
    a = fmpq_mat([[fmpq(1, i+j+2) for i in range(8)] for j in range(8)]).det()
    b = fmpq_mat([[fmpq(1, i+j+2)-fmpq(1, i+j+3)
                   for i in range(7)] for j in range(7)]).det()
    paid(a)
    paid(b)
    print("degree-7 beta Jacobi endpoints and terminal mass: -1/1430, 1/1430, 1/72")
    print("weighted moment Gram determinants and all used denominators use only primes <=16")


if __name__ == "__main__":
    main()
