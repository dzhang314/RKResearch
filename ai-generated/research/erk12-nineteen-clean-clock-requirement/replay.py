"""ERK12 clean clocks: exact ordered-pair and ordered-triple rank receipts."""
from fractions import Fraction
from itertools import product

D = [-1, 20, -120, 300, -330, 132]
P = 13


def compositions(k, n):
    if n == 1:
        yield (k,)
    else:
        for i in range(k + 1):
            for tail in compositions(k - i, n - 1):
                yield (i,) + tail


def shift(m, a):
    return tuple(x + y for x, y in zip(m, a))


def add_term(f, a, c):
    v = (f.get(a, 0) + c) % P
    if v:
        f[a] = v
    elif a in f:
        del f[a]


def determinant(matrix):
    det = 1
    for i in range(len(matrix)):
        j = next((j for j in range(i, len(matrix)) if matrix[j][i]), None)
        if j is None:
            return 0
        if j != i:
            matrix[i], matrix[j] = matrix[j], matrix[i]
            det = -det
        c = matrix[i][i]
        det = det * c % P
        inv = pow(c, -1, P)
        for j in range(i + 1, len(matrix)):
            t = matrix[j][i] * inv % P
            if t:
                matrix[j] = [(a - t * b) % P
                             for a, b in zip(matrix[j], matrix[i])]
    return det


class OrderedRoots:
    """Rank 5*4*...*(6-r) algebra defined by monic divided differences."""

    def __init__(self, r):
        self.r = r
        self.one = (0,) * r
        self.roots = tuple(tuple(int(i == j) for i in range(r))
                           for j in range(r))
        self.basis = list(product(*(range(5 - j) for j in range(r))))
        self.relations = []
        for j in range(r):
            # D[u_0,...,u_j] / 132, less its leading u_j**(5-j).
            lead = tuple(5 - j if i == j else 0 for i in range(r))
            self.relations.append({
                a + (0,) * (r - j - 1): D[k] * pow(D[5], -1, P) % P
                for k in range(j, 6)
                for a in compositions(k - j, j + 1)
                if a + (0,) * (r - j - 1) != lead
            })

    def reduce(self, f):
        for j in reversed(range(self.r)):
            while f:
                a = max(f, key=lambda a: a[j])
                if a[j] < 5 - j:
                    break
                c = f.pop(a)
                tail = list(a)
                tail[j] -= 5 - j
                for m, v in self.relations[j].items():
                    add_term(f, shift(m, tail), -c * v)
        return f

    def multiplication_determinant(self, f):
        rows = []
        for m in self.basis:
            rem = self.reduce({shift(a, m): c for a, c in f.items()})
            rows.append([rem.get(a, 0) for a in self.basis])
        return determinant(rows)

    def model_primitive_determinant(self, terms, eta, sigma=None):
        """Integrate x times a model, optionally multiplied by x-sigma."""
        f = {}
        for x_degree, root_powers, coefficient in terms:
            powers = [(x_degree + 2, self.one, 1)] if sigma is None else [
                (x_degree + 3, self.one, 1), (x_degree + 2, sigma, -1)
            ]
            for n, a, sign in powers:
                m = tuple(i + j + n * t for i, j, t in zip(root_powers, a, eta))
                add_term(f, m, sign * coefficient * pow(n, -1, P))
        return self.multiplication_determinant(f)

    def primitive_determinant(self, eta, sigma=None):
        divided_difference = (
            (x_degree, root_powers, D[k])
            for k in range(self.r, 6)
            for x_degree, *root_powers in compositions(k - self.r, self.r + 1)
        )
        return self.model_primitive_determinant(divided_difference, eta, sigma)


# Check D's orthogonality, normalization test, and the last omitted-label test.
for j in range(5):
    assert sum(Fraction(d, i + j + 2) - Fraction(d, i + j + 3)
               for i, d in enumerate(D)) == 0
assert sum(Fraction(d, i + 2) for i, d in enumerate(D)) == Fraction(1, 42)

pair = OrderedRoots(2)
u, v = pair.roots
cases = [
    ("pair: 1", pair, pair.one, None, 10),
    ("pair: u", pair, u, None, 3),
    ("pair: u excluding v", pair, u, v, 1),
    ("pair: u excluding 1", pair, u, pair.one, 4),
    ("pair: 1 excluding u", pair, pair.one, u, 1),
]
triple = OrderedRoots(3)
u, v, w = triple.roots
cases += [
    ("triple: 1", triple, triple.one, None, 1),
    ("triple: u", triple, u, None, 9),
]
for name, ring, eta, sigma, want in cases:
    got = ring.primitive_determinant(eta, sigma)
    assert got == want, (name, got, want)
    print(f"{name}: determinant {got} modulo {P}")


# Sole dirty clock: squarefreeness and the same primitives for model x-alpha.
single = OrderedRoots(1)
got = single.multiplication_determinant({(i - 1,): i * d % P for i, d in enumerate(D) if i})
assert got == 5
print("squarefree D: derivative determinant", got)

u, = single.roots
a, b = pair.roots
s, t, w = triple.roots
for name, ring, eta, alpha, sigma, want in [
    ("first at 1", single, single.one, u, None, 2),
    ("first at second root", pair, b, a, None, 7),
    ("next at 1", pair, pair.one, a, b, 9),
    ("next after 1", pair, b, a, pair.one, 6),
    ("next at third root", triple, w, s, t, 9),
]:
    got = ring.model_primitive_determinant([(1, ring.one, 1), (0, alpha, -1)], eta, sigma)
    assert got == want, (name, got, want)
    print(f"dirty primitive ({name}): determinant {got} modulo {P}")
