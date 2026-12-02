#!/usr/bin/env python3
"""Exact QQ maximal-minor and Sylvester resultant receipts (SymPy 1.14)."""
import sympy as s

x, y = s.symbols("x y")


def matrix(n):
    return s.Matrix([
        [s.Rational(1, k+j+4)-(x+y)/(k+j+3)+x*y/(k+j+2)
         for j in range(n+1)] for k in range(5)
    ] + [
        [x**j/s.Integer(j+2) for j in range(n+1)],
        [sum(y**i for i in range(j+1))/s.Integer(j+1) for j in range(n+1)],
    ])


def minor(M, rows):
    p = s.Poly(M[list(rows), :].det(method="domain-ge"), x, y, domain=s.QQ)
    assert not p.is_zero
    d, integral = p.clear_denoms()
    c, primitive = integral.primitive()
    assert d != 0 and c != 0
    assert (s.Rational(c)/s.Rational(d))*primitive == p
    return primitive


def gcd_degrees(polynomials):
    G = s.Poly(0, x, domain=s.QQ)
    degrees = []
    for p in polynomials:
        assert not p.is_zero
        G = G.gcd(p)
        degrees.append(G.degree())
    assert G == s.Poly(1, x, domain=s.QQ)
    return degrees


def run_case(n, fixed_rows, fixed_degrees, moving_rows, moving_degrees, res_gcd):
    M = matrix(n)
    E = M.subs(y, 1)
    q_fixed = [s.Poly(minor(E, rows).as_expr(), x, domain=s.QQ)
               for rows in fixed_rows]
    assert [p.degree() for p in q_fixed] == fixed_degrees
    assert gcd_degrees(q_fixed) == [fixed_degrees[0], 0]
    print(f"degree {n}, y=1: two minor degrees {fixed_degrees}, exact QQ[x] gcd 1")

    A0 = minor(M, range(n+1))
    assert A0.degree_list() == (n+1, n+1)
    B = [minor(M, rows) for rows in moving_rows]
    assert [p.degree_list() for p in B] == moving_degrees
    res = [s.Poly(s.resultant(A0.as_expr(), p.as_expr(), y), x, domain=s.QQ)
           for p in B]
    assert [p.degree() for p in res] == [res_gcd[0]]*3
    ladder = gcd_degrees(res)
    assert ladder == res_gcd
    print(f"degree {n}, y!=1: three resultant degrees {[p.degree() for p in res]}; "
          f"successive exact QQ[x] gcd degrees {ladder}")


def main():
    run_case(3, [(0,1,2,3),(0,1,2,4)], [4,4],
             [(0,1,2,5),(0,1,2,6),(0,1,3,5)],
             [(6,3),(3,6),(6,3)], [36,12,0])
    run_case(4, [(0,1,2,3,4),(0,1,2,3,5)], [5,8],
             [(0,1,2,3,5),(0,1,2,3,6),(0,1,2,4,5)],
             [(8,4),(4,8),(8,4)], [60,20,0])
    print("both original degree cases excluded, including endpoint y=1")


if __name__ == "__main__":
    main()
