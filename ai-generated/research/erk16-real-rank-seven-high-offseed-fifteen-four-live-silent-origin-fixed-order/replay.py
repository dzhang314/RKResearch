"""Fixed Lobatto numerical-zero and fixed Radau physical-order kernel tests."""

from fractions import Fraction
from itertools import permutations
from math import comb, isqrt


def evaluate(poly, x, prime):
    value = 0
    for coeff in reversed(poly):
        value = (value * x + coeff) % prime
    return value


def multiply_linear(poly, root, prime):
    ans = [0] * (len(poly) + 1)
    for i, coeff in enumerate(poly):
        ans[i] = (ans[i] - root * coeff) % prime
        ans[i + 1] = (ans[i + 1] + coeff) % prime
    return ans


def integral(poly, stop, prime):
    return sum(
        coeff * pow(stop, i + 1, prime) * pow(i + 1, -1, prime)
        for i, coeff in enumerate(poly)
    ) % prime


def solve(matrix, rhs, prime):
    work = [list(row) + [value] for row, value in zip(matrix, rhs)]
    for k in range(len(work)):
        pivot = next(i for i in range(k, len(work)) if work[i][k])
        work[k], work[pivot] = work[pivot], work[k]
        inverse = pow(work[k][k], -1, prime)
        work[k] = [x * inverse % prime for x in work[k]]
        for i in range(len(work)):
            if i != k:
                coeff = work[i][k]
                work[i] = [(x - coeff * y) % prime for x, y in zip(work[i], work[k])]
    return [row[-1] for row in work]


def test(poly, include_zero, prime, expected):
    assert all(prime % d for d in range(2, isqrt(prime) + 1))
    assert poly[-1] % prime and evaluate(poly, 0, prime)
    assert evaluate(poly, 1, prime)
    roots = [x for x in range(2, prime) if evaluate(poly, x, prime) == 0]
    assert len(roots) == 7
    grid = ([0, 1] if include_zero else [1]) + roots
    M, weights = {}, {}
    for a in grid:
        cardinal_numerator = [1]
        for z in grid:
            if z != a:
                cardinal_numerator = multiply_linear(cardinal_numerator, z, prime)
        M[a] = integral(cardinal_numerator, 1, prime)
        weights[a] = M[a] * pow(evaluate(cardinal_numerator, a, prime), -1, prime) % prime
    gram = [[pow(i + j + 2, -1, prime) for j in range(8)] for i in range(8)]
    product, count = 1, 0
    if include_zero:
        P = [0] + solve(gram, [weights[0]] + [0] * 7, prime)
        for a, xi in permutations(roots, 2):
            delta = (
                M[xi] * integral(P, xi, prime) * pow(xi, -1, prime)
                - M[a] * integral(P, a, prime) * pow(a, -1, prime)
            ) % prime
            assert delta, (a, xi)
            product = product * delta % prime
            count += 1
        assert count == 42
        label = "Lobatto numerical-zero"
    else:
        for j, u, v in permutations(roots, 3):
            rhs = [weights[j] * pow(j, k, prime) % prime for k in range(8)]
            P = [0] + solve(gram, rhs, prime)
            mj, mu, mv = [M[x] * integral(P, x, prime) % prime for x in (j, u, v)]
            delta = ((v - j) * (mu - mj) - (u - j) * (mv - mj)) % prime
            assert delta, (j, u, v)
            product = product * delta % prime
            count += 1
        assert count == 210
        label = "fixed right-Radau"
    assert product == expected
    print(f"{label}, prime {prime}: roots {' '.join(map(str, roots))}")
    print(f"{label}, prime {prime}: {count} nonzero tests, product {product}")


def main():
    legendre = [(-1)**(8 - j) * comb(8, j) * comb(8 + j, j) for j in range(9)]
    derivative = [(j + 1) * legendre[j + 1] for j in range(8)]
    radau = [-1, 63, -945, 5775, -17325, 27027, -21021, 6435]
    for k in range(7):
        assert sum(
            Fraction(coeff, (j + k + 1) * (j + k + 2))
            for j, coeff in enumerate(radau)
        ) == 0
    print("fixed right-Radau: seven rational orthogonality identities")
    for prime, expected in ((1033, 762), (100483, 72252)):
        test(derivative, True, prime, expected)
    for prime, expected in ((77569, 67274), (118571, 62424)):
        test(radau, False, prime, expected)


if __name__ == "__main__":
    main()
