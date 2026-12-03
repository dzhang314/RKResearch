"""Coefficient checks for the terminal two-port proof (Python standard library only)."""
from fractions import Fraction as Q

# Variable order in the sparse coefficient representation.
names = ('X', 'a', 'u', 'h', 'b_plus', 'b_minus', 'w_plus', 'w_minus')
n = len(names)
zero = (0,) * n

class Polynomial:
    def __init__(self, terms=0):
        if isinstance(terms, (int, Q)):
            terms = {zero: terms}
        self.terms = {ex: Q(coeff) for ex, coeff in terms.items() if coeff}

    @staticmethod
    def of(x):
        return x if isinstance(x, Polynomial) else Polynomial(x)

    def __add__(self, other):
        terms = dict(self.terms)
        for k, v in self.of(other).terms.items():
            terms[k] = terms.get(k, 0) + v
        return Polynomial(terms)

    __radd__ = __add__

    def __mul__(self, other):
        terms = {}
        for x, c in self.terms.items():
            for y, d in self.of(other).terms.items():
                xy = tuple(i+j for i, j in zip(x, y))
                terms[xy] = terms.get(xy, 0) + c*d
        return Polynomial(terms)

    __rmul__ = __mul__

    def __neg__(self):
        return -1*self

    def __sub__(self, other):
        return self + -self.of(other)

    def __rsub__(self, other):
        return self.of(other) + -self

    def __pow__(self, n):
        out = Polynomial(1)
        for _ in range(n):
            out *= self
        return out

    def __eq__(self, other):
        return self.terms == self.of(other).terms

def variable(i):
    return Polynomial({tuple(int(j == i) for j in range(n)): 1})

def integral_to_one(p, start):
    start = Polynomial.of(start)
    return sum(Polynomial({(0,) + e[1:]: coeff / (e[0]+1)}) *
               (1-start**(e[0]+1)) for e, coeff in p.terms.items())

X, a, u, h, bp, bm, wp, wm = map(variable, range(n))
q1 = X-a
q2 = (X-a)*(3*X-a-2)
assert integral_to_one(q1, u) == Q(1, 2)*((1-a)**2-(u-a)**2)
assert integral_to_one(q1, a) == Q(1, 2)*(1-a)**2
assert integral_to_one(q2, u) == (u-a)**2*(1-u)
assert integral_to_one(q2, a) == 0
print('Exact terminal primitive factors and stop values passed.')

assert integral_to_one(Polynomial(1), a) == 1-a
assert integral_to_one(1-X, a) == Q(1, 2)*(1-a)**2
print('Exact first and quadratic repair integrals passed.')

assert h*bm - (-h)*bp == h*(bp+bm)
assert bp*wp + bm*wm == bp*(wp-wm) + (bp+bm)*wm
print('Exact two-site determinant and fifth-weight identities passed.')
