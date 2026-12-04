"""Exact split-prime replay for the two masked primitive determinant."""

from itertools import combinations
from math import comb, isqrt


def multiply(a, b, prime):
    result = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            result[i + j] = (result[i + j] + ai * bj) % prime
    return result


def evaluate(poly, x, prime):
    result = 0
    for coeff in reversed(poly):
        result = (x * result + coeff) % prime
    return result


def integral(poly, start, stop, prime):
    return sum(
        coeff * (pow(stop, i + 1, prime) - pow(start, i + 1, prime))
        * pow(i + 1, -1, prime)
        for i, coeff in enumerate(poly)
    ) % prime


def main():
    prime = 100483
    assert all(prime % d for d in range(2, isqrt(prime) + 1))
    # The shifted Legendre polynomial of degree eight, in ascending order.
    legendre = [(-1)**(8 - j) * comb(8, j) * comb(8 + j, j) for j in range(9)]
    derivative = [(j + 1) * legendre[j + 1] % prime for j in range(8)]
    assert derivative[-1] and evaluate(derivative, 0, prime)
    assert evaluate(derivative, 1, prime)
    roots = [x for x in range(2, prime) if evaluate(derivative, x, prime) == 0]
    assert len(roots) == 7
    print("prime:", prime)
    print("proper roots:", *roots)
    expected_counts = [42, 252, 630, 840, 630]
    expected_products = [71413, 7810, 2153, 52829, 44016]
    for degree, (expected_count, expected_product) in enumerate(
        zip(expected_counts, expected_products)
    ):
        checked = 0
        product = 1
        for chosen in combinations([0] + roots, degree):
            J = [1]
            for theta in chosen:
                J = multiply(J, [-theta, 1], prime)
            left_poly = [0] + J
            right_poly = multiply(J, [1, -1], prime)
            for a in roots:
                if a in chosen:
                    continue
                L0 = integral(left_poly, 0, a, prime)
                L1 = integral([0] + left_poly, 0, a, prime)
                for beta in roots:
                    if beta == a or beta in chosen:
                        continue
                    R0 = integral(right_poly, beta, 1, prime)
                    R1 = integral([0] + right_poly, beta, 1, prime)
                    determinant = (L1 * R0 - L0 * R1) % prime
                    assert determinant, (chosen, a, beta)
                    product = product * determinant % prime
                    checked += 1
        assert (checked, product) == (expected_count, expected_product)
        print(f"degree {degree}: {checked} determinants, product {product}")


if __name__ == "__main__":
    main()
