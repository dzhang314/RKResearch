"""Exact rational-polynomial replay of the DIRK14 centered clock exclusion."""
from itertools import permutations, product

import sympy as sp
from sympy.polys.rings import ring

x, a = sp.symbols("x a")
center = sp.Rational(1, 2)
d6 = sp.jacobi(6, 1, 1, 2 * x - 1)
p = x * (x - a)


def primitive(f):
    return sum(c * x ** (k + 1) / (k + 1) for (k,), c in sp.Poly(f, x).terms())


def integral(f):
    return sum(c / (k + 1) for (k,), c in sp.Poly(f, x).terms())


def trace(f, z=a):
    j = primitive(f)
    return sp.expand(center * d6.subs(x, center) * j.subs(x, z)
                     - z * d6.subs(x, z) * j.subs(x, center))


def det(rows):
    result = rows[0][0] * 0
    for perm in permutations(range(4)):
        parity = sum(perm[i] > perm[j] for i in range(4) for j in range(i + 1, 4))
        term = (-1) ** parity
        for i, j in enumerate(perm):
            term *= rows[i][j]
        result += term
    return result


def check_mirrored():
    raw = [trace(p**2 * x**j) for j in range(3)]
    common = a * (2 * a - 1)
    v = [sp.Poly(t, a, domain=sp.QQ).exquo(sp.Poly(common, a)).as_expr()
         for t in raw]
    assert sp.Poly(sp.gcd_list(v), a).degree() == 0
    for k in range(3):
        f = [sp.expand(p**2 * (v[k] * x**j - v[j] * x**k))
             for j in range(3) if j != k]
        g = [sp.expand(z.subs(x, 1 - x)) for z in f]
        df, dg = ([sp.diff(z, x) for z in u] for u in (f, g))
        jf = [primitive(z) for z in f]

        def row(left, right, m):
            return [sp.Poly(integral(u * w * (x - center)**m), a, domain=sp.QQ)
                    for u, w in product(left, right)]

        rows = [row(f, g, 0), row(f, g, 1), row(jf, g, 0),
                row(df, dg, 1), row(df, dg, 2), row(f, dg, 2)]
        minors = [det([rows[i] for i in ind])
                  for ind in [(0, 1, 2, 4), (0, 1, 2, 5), (0, 2, 3, 4)]]
        gcd = sp.gcd(sp.gcd(minors[0], minors[1]), minors[2]).monic()
        assert gcd == sp.Poly(v[k]**4, a, domain=sp.QQ).monic()
        print(f"trace coordinate {k}: verified three minors (gcd degree {gcd.degree()})")


def tensor_minors(c, modulus=None, left=a, free=a):
    b = sp.Symbol("b")
    coefficients, _, _ = ring(f"b,{free}", sp.QQ)
    integrands, X, _, _ = ring(f"x,b,{free}", sp.QQ)

    def basis(z, d):
        pz = x * (x - z)
        v = []
        for j in range(3):
            f = primitive(pz**2 * x**j)
            v.append(sp.cancel((d * d6.subs(x, d) * f.subs(x, z)
                                - z * d6.subs(x, z) * f.subs(x, d))
                               / (z * d * (z - d))))
        return v[0], [sp.expand(pz**2 * (v[0] * x**j - v[j])) for j in (1, 2)]

    va, f = basis(left, c)
    vb, g = basis(b, 1 - c)
    pivot_factor = coefficients.from_expr(va)**2 * coefficients.from_expr(vb)**2
    f = [integrands.from_expr(z) for z in f]
    g = [integrands.from_expr(sp.expand(z.subs(x, 1 - x))) for z in g]
    df, dg = ([z.diff(X) for z in u] for u in (f, g))
    jf = [integrands.from_dict({(i + 1, j, k): c / (i + 1)
                                for (i, j, k), c in z.items()}) for z in f]

    def row(left, right, degree):
        out = []
        for u, v in product(left, right):
            terms = {}
            for (i, j, k), value in (u * v * (X - integrands.from_expr(c))**degree).items():
                terms[j, k] = terms.get((j, k), 0) + value / (i + 1)
            out.append(coefficients.from_dict(terms))
        return out

    common = [row(f, g, 0), row(f, g, 1), row(jf, g, 0)]
    raw = [common + [extra] for extra in (row(df, dg, 2), row(f, dg, 2))]
    if modulus is None:
        target = coefficients

        def reduce(p):
            return target.from_expr(p)
    else:
        target, _, _ = ring(f"b,{free}", sp.GF(modulus))

        def reduce(p):
            return target.from_dict({
                monomial: (int(v.numerator) * pow(int(v.denominator), -1, modulus))
                % modulus for monomial, v in coefficients.from_expr(p).items()
            })

    pivot_factor = reduce(pivot_factor.as_expr())
    minors = [det([[reduce(p.as_expr()) for p in row] for row in m])
              .exquo(pivot_factor) for m in raw]
    assert all(z.degrees() == (22, 22) for z in minors)
    return reduce, minors


def check_nonmirrored():
    b = sp.Symbol("b")
    m = sp.Poly(sp.jacobi(5, 1, 1, 2 * x - 1), x).exquo(
        sp.Poly(x - center, x)).as_expr()
    reduce, minors = tensor_minors(center)
    quartic = reduce(sp.cancel(
        (m.subs(x, a) * d6.subs(x, b) - d6.subs(x, a) * m.subs(x, b))
        / ((b - a) * (b + a - 1))))
    assert quartic.degree(0) == 4
    resultants = [minor.resultant(quartic) for minor in minors]
    assert all(z.degree() == 176 for z in resultants)
    assert resultants[0].gcd(resultants[1]).is_one
    print("nonmirrored clocks: two exact degree-176 resultants are coprime")


def offcenter_resultants(left, c, free, modulus=None):
    b = sp.Symbol("b")
    d5 = sp.jacobi(5, 1, 1, 2 * x - 1)

    def wedge(z):
        return d5.subs(x, z) * d6.subs(x, c) - d6.subs(x, z) * d5.subs(x, c)

    numerator = (sp.cancel(wedge(left) / (left - c))
                 * (1 - b - c) * d6.subs(x, 1 - b)
                 - d6.subs(x, left) * wedge(1 - b))
    reduce, minors = tensor_minors(c, modulus, left=left, free=free)
    quintic = reduce(sp.cancel(numerator / ((1 - b - left) * (1 - b - c))))
    assert quintic.degrees() == (5, 5)
    resultants = [minor.resultant(quintic) for minor in minors]
    assert all(z.degree() == 220 for z in resultants)
    return resultants


def check_offcenter_specialization():
    # The central-clock sample retains the upper bound on the degree in a.
    f, g = offcenter_resultants(a, sp.Rational(1, 3), a, 1009)
    assert f.gcd(g).is_one
    print("fixed center: two degree-220 resultants coprime modulo 1009")

    # The fixed left clock tests whether both resultants are identically
    # zero in the left clock at an admissible central clock.
    c = sp.Symbol("c")
    f, g = offcenter_resultants(sp.Rational(1, 3), c, c)
    forbidden = f.ring.from_expr(d6.subs(x, c)).monic()
    assert f.gcd(g).monic() == forbidden**10
    print("fixed left clock: exact resultant gcd is the monic Lobatto factor^10")


def check_jacobi_centers():
    factor = sp.Poly(66*x**4 - 132*x**3 + 84*x**2 - 18*x + 1, x)
    assert factor.is_irreducible
    assert sp.Poly(sp.jacobi(5, 1, 1, 2*x - 1), x) == (
        6 * sp.Poly(2*x - 1, x) * factor)
    sample = sp.Integer(403)
    assert factor.eval(sample) % 1009 == 0
    assert d6.subs(x, sample) % 1009 != 0
    f, g = offcenter_resultants(a, sample, a, 1009)
    assert f.gcd(g).is_one
    print("Jacobi centers: degree-220 coprime sample excludes the quartic factor")


if __name__ == "__main__":
    check_mirrored()
    check_nonmirrored()
    check_offcenter_specialization()
    check_jacobi_centers()
