#!/usr/bin/env python3
"""Exact degree-five beta Jacobi moment and paid-unit check."""
from fractions import Fraction
from math import comb, factorial


def main():
    # The fifth derivative of Y^6 (1-Y)^6, in ascending order.
    derivative = [0] + [
        (-1) ** j * comb(6, j) * factorial(6 + j) // factorial(1 + j)
        for j in range(7)
    ]
    quotient = []
    for i in range(6):
        quotient.append(derivative[i + 1] + (quotient[-1] if i else 0))
    assert derivative[0] == 0 and derivative[7] == -quotient[-1]
    jacobi = [-Fraction(factorial(7), factorial(12)) * x for x in quotient]
    assert jacobi[-1] == 1

    beta_extended = sum(Fraction((-1) ** j * comb(6, j), 7 + j) for j in range(7))
    assert beta_extended == Fraction(factorial(6)**2, factorial(13))
    expected = Fraction(factorial(7) * factorial(5), factorial(12)) * beta_extended
    moment = [
        sum(co * Fraction(1, (i + j + 2) * (i + j + 3)) for i, co in enumerate(jacobi))
        for j in range(6)
    ]
    assert moment[:5] == [0] * 5
    assert moment[5] == expected == Fraction(1, 2**5 * 3**3 * 7 * 11**2 * 13)
    # Every prime divisor is paid; a prime can occur twice in the unit.
    assert factorial(16)**2 % expected.denominator == 0
    print("monic degree-five Jacobi coefficients:", ", ".join(map(str, jacobi)))
    print("Y(1-Y) moments, powers 0 through 5:", ", ".join(map(str, moment)))
    print("six exact moments checked; last is a paid unit")


if __name__ == "__main__":
    main()
