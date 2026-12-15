"""Exact three-receiver pencil guard for eight distinct ERK12 living clocks."""

if not __debug__:
    raise RuntimeError("Assertions are the certificate.")

from sympy import Matrix, Poly, Rational, Symbol, expand, oo, sqrt

t = Symbol('t')
d = sqrt(6)


def D5(x):
    return 132*x**5-330*x**4+300*x**3-120*x**2+20*x-1


def D4(x):
    return 42*x**4-84*x**3+56*x**2-14*x+1


clock = [t, (6+d)*Rational(1, 10)*t, (6-d)*Rational(1, 10)*t]
matrix = Matrix([[expand(D5(x)), expand(D4(x)), expand(x*D5(x))]
                 for x in clock])
det_poly = Poly(expand(matrix.det(method='domain-ge')/d), t)
p = det_poly.exquo(Poly(t**3, t)).primitive()[1]
expected = Poly(
    3704778*t**12 - 37047780*t**11 + 161363664*t**10
    - 406590030*t**9 + 662573439*t**8 - 737952930*t**7
    + 577673622*t**6 - 321275340*t**5 + 126534222*t**4
    - 34631940*t**3 + 6306300*t**2 - 693000*t + 35000, t)
assert (p-expected).is_zero
assert p.count_roots(-oo, oo) == 6
assert p.count_roots(0, 1) == 4
assert p.count_roots(1, oo) == 2
print('Eight distinct living clocks / quiet third-last: 6 candidate real pencils')
