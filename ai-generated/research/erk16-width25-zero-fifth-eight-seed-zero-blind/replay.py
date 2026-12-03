#!/usr/bin/env python3
"""Exact zero-blind last-three-port obstruction for normalized ERK16."""

from itertools import combinations

from flint import fmpq_poly, fq_default_ctx, fq_default_poly_ctx, nmod_poly

P = 103


def main():
    X = fmpq_poly([0, 1])
    wt = X * (1 - X)
    numerator = wt**8
    for _ in range(7):
        numerator = numerator.derivative()
    jac, rem = divmod(numerator, wt)
    assert rem.is_zero() and jac.degree() == 7
    jac /= jac[7]
    assert jac(1 - X) == -jac
    assert all((wt * jac * X**j).integral()(1) == 0 for j in range(7))
    reduced = nmod_poly([
        int(a.numerator) * pow(int(a.denominator), -1, P) % P for a in jac
    ], P)
    assert reduced(0) != 0 and reduced(1) != 0
    assert reduced.gcd(reduced.derivative()).is_one()

    F = fq_default_ctx(P, 4, "w")
    K = fq_default_poly_ctx(F)
    x, zero, one = K.gen(), F(0), F(1)
    J = K([int(a) for a in reduced])
    roots = [a for a, multiplicity in J.roots() if multiplicity == 1]
    assert len(roots) == len(set(roots)) == 7
    assert all(a != zero and a != one for a in roots)

    def integral(f, t=1):
        return K([zero] + [a * F(pow(i + 1, -1, P)) for i, a in enumerate(f)])(t)

    def hull(nodes):
        result = K(1)
        for a in nodes:
            result *= x - a
        return result

    def rank(matrix, cols):
        rows = [list(row) for row in matrix]
        n = 0
        for j in range(cols):
            pivot = next((i for i in range(n, len(rows)) if rows[i][j] != 0), None)
            if pivot is None:
                continue
            rows[n], rows[pivot] = rows[pivot], rows[n]
            c = rows[n][j]
            rows[n] = [a / c for a in rows[n]]
            for i in range(n + 1, len(rows)):
                c = rows[i][j]
                if c != 0:
                    rows[i] = [a - c*b for a, b in zip(rows[i], rows[n])]
            n += 1
        return n

    def kernel(A,n):
        A=[list(r) for r in A]
        piv=[]
        for j in range(n):
            row=next((i for i in range(len(piv),len(A)) if A[i][j] != 0), None)
            if row is None:continue
            i=len(piv);A[i],A[row]=A[row],A[i]
            c=A[i][j];A[i]=[a/c for a in A[i]]
            for k,r in enumerate(A):
                if k!=i and r[j] != 0:
                    A[k]=[a-r[j]*b for a,b in zip(r,A[i])]
            piv.append(j)
        basis=[]
        for j in range(n):
            if j in piv:continue
            v=[zero]*n;v[j]=one
            for i,k in enumerate(piv):v[k]=-A[i][j]
            basis.append(v)
        return basis
    count = 0
    f = [x*hull(roots[j] for j in range(7) if j != i) for i in range(7)]
    assert all(f[i](roots[i]) != 0 for i in range(7))
    L = [[integral(f[i], roots[j]) for j in range(7)] for i in range(7)]
    for J in combinations(range(7), 5):
        extra = [j for j in range(7) if j not in J]
        fixed = [roots[j] for j in J]
        for fifth in J:
            ports = [fifth] + extra
            cols = [[L[i][j] for j in J] for i in ports]
            orth = kernel(cols, 5)
            assert len(orth) == 2
            meet = kernel(orth + [[a*b for a,b in zip(row, fixed)] for row in orth], 5)
            assert len(meet) == 1
            generator = meet[0]
            assert any(a != 0 for a in generator)
            assert rank(cols + [[a*a*b for a,b in zip(fixed, generator)]], 5) == 4
            count += 1
    assert count == 105
    print("105 zero-blind geometries: last-three port span rank three and first clock intersection a line")
    print("105 exact squared-clock marks of the line generator outside that port span")


if __name__ == "__main__":
    main()
