"""Exact rational quadrature support certificates; no tableau assumptions."""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import prod

FACTORS = ((0, 1), (1, 1), (2, 1), (3, 1), (1, 0), (1, 2))


def product_polynomial(types):
    coefficients = [1]
    for kind in types:
        a, b = FACTORS[kind]
        next_coefficients = [0] * (len(coefficients) + 1)
        for j, c in enumerate(coefficients):
            next_coefficients[j] = (next_coefficients[j] + a*c) % 8
            next_coefficients[j+1] = (next_coefficients[j+1] + b*c) % 8
        coefficients = next_coefficients
    return coefficients


def scaled_moment(d):
    n = d + 1
    two_part = n & -n
    assert 16 % two_part == 0
    return (16 // two_part) * pow(n // two_part, -1, 8) % 8


def support_counts(order, nodes):
    shifts = order - nodes
    moments = [scaled_moment(d) for d in range(order)]

    def evaluate(coefficients, extra=0):
        return [sum(c*moments[j+i+extra] for i, c in enumerate(coefficients))
                for j in range(shifts)]

    count4 = count8 = 0
    for types in combinations_with_replacement(range(6), nodes):
        base = evaluate(product_polynomial(types))
        if any(b % 4 for b in base):
            continue
        count4 += 1
        span = {0}
        for kind in set(types):
            remaining = list(types)
            remaining.remove(kind)
            correction = evaluate(product_polynomial(remaining), extra=int(kind >= 4))
            mask = sum((m % 2) << j for j, m in enumerate(correction))
            span |= {value ^ mask for value in span}
        target = sum(((b // 4) % 2) << j for j, b in enumerate(base))
        count8 += target in span
    return count4, count8


def symmetric_rule():
    # Possible (numerator square, denominator square) residues of a^2.
    square_pairs = sorted({(a*a % 32, b*b % 32)
                           for a in range(32) for b in range(32) if (a | b) & 1})
    for triples in combinations_with_replacement(square_pairs, 3):
        u, U = zip(*triples)
        value = (35*prod(U)-45*sum(u[i]*prod(U[j] for j in range(3) if j!=i)
                                  for i in range(3))
                 +63*sum(U[i]*prod(u[j] for j in range(3) if j!=i)
                         for i in range(3))-105*prod(u))
        assert value % 32
    x = tuple(Fraction(a, b) for a,b in [(1,1),(1,5),(7,9),(5,13)])
    w = tuple(Fraction(a, b) for a,b in [(46201,1451520),(4609375,32864832),
                                        (176969853,1001960960),(815730721,5391671040)])
    assert all(c > 0 for c in w) and len(set(x)) == 4 and all(0 < t <= 1 for t in x)
    for j in range(5):
        assert 2*sum(wi*xi**(2*j) for wi,xi in zip(w,x)) == Fraction(1,2*j+1)
    defect = 2*sum(wi*xi**10 for wi,xi in zip(w,x)) - Fraction(1,11)
    assert defect == Fraction(235264,169401375)
    print("symmetric order ten: mod32 excludes seven; eight-node degree-ten defect", defect)


if __name__ == "__main__":
    for order, expected in zip(range(16,21), (1233,1658,1883,2308,2551)):
        observed = support_counts(order, order-4)
        assert observed == (expected,0), (order, observed)
        print("order", order, "nodes", order-4, "mod4/mod8 survivors", observed)
    symmetric_rule()
