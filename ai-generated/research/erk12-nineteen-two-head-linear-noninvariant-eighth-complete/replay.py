from fractions import Fraction
from itertools import product


def zeros(n):
    return [[0 for _ in range(n)] for _ in range(n)]


def mul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


# Forward scalar model on monomials through the actual grade-six input cap.
for degree in range(7):
    assert (Fraction(1, (degree + 1) * (degree + 2))
            + Fraction(1, degree + 2) - Fraction(1, degree + 1)) == 0

# Basis test for both monomial simultaneous-zero equations used in the tail.
for i, j in product(range(1, 4), repeat=2):
    if i < j:
        assert Fraction(1, j + 1) - Fraction(1, i + 1) != 0

# Exact sparse lower-triangular test of original column orientation.
# Use a signed rational row with arbitrary earlier coefficients and latest
# original support m; include signed clocks, zero and coincident earlier
# clocks.  The proof uses only the symbolic one-edge formula, not this model.
n = 19
for m in [13, 14]:
    a = zeros(n)
    c = zeros(n)
    for i in range(n):
        for j in range(i):
            a[i][j] = Fraction(2 * i - j - 7, (2 + i + j))
        c[i][i] = ([-2, -2, 0, 0, 3, -3, 5][i % 7])
    # Choose different clocks at the one adjacent pair under test.
    c[m - 2][m - 2], c[m - 1][m - 1] = Fraction(7, 3), Fraction(-2, 5)
    score = [[Fraction(1-i, n) if i < m else 0 for i in range(n)]]
    a2, ac, ca = mul(a, a), mul(a, c), mul(c, a)
    r = [[a2[i][j] + ac[i][j] - ca[i][j] for j in range(n)] for i in range(n)]
    read = mul(score, r)[0]
    assert read[m - 1:] == [0] * (n - m + 1)
    assert read[m - 2] == (score[0][m - 1] * a[m - 1][m - 2]
                           * (c[m - 2][m - 2] - c[m - 1][m - 1])) != 0

print("noninvariant eighth commutator: seven exact scalar grades, both literal edges")
