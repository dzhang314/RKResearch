"""Fixed Lobatto left masks where the supported clock is a selected J root."""

from itertools import combinations
from math import comb, isqrt


def multiply(a, b, prime):
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            out[i + j] = (out[i + j] + ai * bj) % prime
    return out


def evaluate(poly, x, prime):
    out = 0
    for coeff in reversed(poly):
        out = (x * out + coeff) % prime
    return out


def integral_from_zero(poly, x, prime):
    return sum(
        coeff * pow(x, i + 1, prime) * pow(i + 1, -1, prime)
        for i, coeff in enumerate(poly)
    ) % prime


def main():
    prime = 100483
    assert all(prime % d for d in range(2, isqrt(prime) + 1))
    legendre = [(-1)**(8 - j) * comb(8, j) * comb(8 + j, j) for j in range(9)]
    derivative = [(j + 1) * legendre[j + 1] % prime for j in range(8)]
    assert derivative[-1] and evaluate(derivative, 0, prime)
    assert evaluate(derivative, 1, prime)
    roots = [x for x in range(2, prime) if evaluate(derivative, x, prime) == 0]
    assert len(roots) == 7
    print("prime:", prime)
    print("proper roots:", *roots)
    counts = ([7, 84, 315, 560, 525], [42, 210, 420, 420, 210])
    products = ([30522, 82735, 71512, 40254, 2860], [34348, 25080, 89242, 47211, 82678])
    for has_extra_x in (False, True):
        mode = int(has_extra_x)
        for degree in range(1, 6):
            checked = 0
            product = 1
            for proper_roots in combinations(roots, degree - (not has_extra_x)):
                selected = list(proper_roots) if has_extra_x else [0, *proper_roots]
                J = [1]
                for theta in selected:
                    J = multiply(J, [-theta, 1], prime)
                for xi in selected:
                    mask = multiply(J, [-xi, 1], prime)
                    if has_extra_x:
                        mask = [0] + mask
                    for a in roots:
                        if a in selected:
                            continue
                        value = integral_from_zero(mask, a, prime)
                        assert value, (selected, xi, a)
                        checked += 1
                        product = product * value % prime
            assert (checked, product) == (counts[mode][degree - 1], products[mode][degree - 1])
            label = "Xmask" if has_extra_x else "anchor"
            print(f"{label}, degree {degree}: {checked} integrals, product {product}")


if __name__ == "__main__":
    main()
