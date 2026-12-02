#!/usr/bin/env python3
"""Exact rational polynomial elimination at visible length-three dormant origin."""
import sympy as s

X,x,y,u = s.symbols("X x y u")
J2 = X**2-s.Rational(6,5)*x*X+s.Rational(3,10)*x**2
J3 = X**3-s.Rational(12,7)*x*X**2+s.Rational(6,7)*x**2*X-s.Rational(4,35)*x**3


def rational_model(f):
    return s.Poly(f, X).terms()


def first_primitive(f, k):
    return s.expand(sum(c*x**(d+k+1)/(d+k+1)
                        for (d,),c in rational_model(f)))


def backward_quotient(f, k):
    return s.expand(sum(c*sum(y**i for i in range(d+k+1))/(d+k+1)
                        for (d,),c in rational_model(f)))


def moment(f, k):
    return s.expand(sum(c/s.Integer(d+k+1) for (d,),c in rational_model(f)))


def primitive(f, variables):
    p = s.Poly(f, *variables, domain=s.QQ)
    assert not p.is_zero
    denominator, integral = p.clear_denoms()
    content, q = integral.primitive()
    assert denominator != 0 and content != 0
    assert q * (s.Rational(content)/s.Rational(denominator)) == p
    return q.as_expr()


def QQx(f):
    return s.Poly(f, x, domain=s.QQ)


def ladder(label, polynomials, expected_degrees, expected_gcd):
    pp = tuple(QQx(p) for p in polynomials)
    degrees = [p.degree() for p in pp]
    assert degrees == expected_degrees, (label,degrees)
    G = QQx(0)
    dims = []
    for p in pp:
        G = G.gcd(p)
        dims.append(G.degree())
    assert G == QQx(1)
    assert dims == expected_gcd, (label,dims)
    print(f"{label}: exact degrees {degrees}, QQ gcd degree ladder {dims}")


def polynomials(R):
    m = [moment(X*(X-x)*(X-y)*R,k) for k in range(6)]
    V = [primitive(m[0]*m[j+1]-m[1]*m[j], (u,y,x)) for j in range(1,5)]
    W = primitive(m[1]*m[3]-m[2]**2, (u,y,x))
    B = [primitive(backward_quotient(R,k), (u,y,x)) for k in (0,1)]
    return V,W,B


def main():
    assert all(first_primitive(R,k)==0 for R in (J2,J3) for k in (1,2))
    V, W, B = polynomials(J2)
    ladder("degree 2, y=1", [V[0].subs(y,1),V[1].subs(y,1)], [6,6], [6,0])
    ladder("degree 2, y!=1", [s.resultant(B[0],p,y) for p in (B[1],V[0])],
           [6,16], [6,0])

    V,W,B = polynomials(J3+u*J2)
    E = [p.subs(y,1) for p in (V[0],V[1],V[2],W)]
    ladder("degree 3, y=1", [s.resultant(E[0],p,u) for p in E[1:]],
           [24,24,24], [24,6,0])

    raw_F = s.Poly(s.resultant(B[0],B[1],u), x,y,domain=s.QQ)
    div = s.Poly((y-1)**2, x,y,domain=s.QQ)
    quot = raw_F.exquo(div)
    assert quot*div == raw_F
    F = primitive(quot.as_expr(), (x,y))
    inner = [primitive(s.resultant(v,b,u), (x,y))
             for v,b in ((V[0],B[0]),(V[0],B[1]),(V[1],B[0]))]
    ladder("degree 3, y!=1", [s.resultant(F,p,y) for p in inner],
           [56,60,56], [56,44,0])
    print("all four degree and endpoint cases excluded exactly, with no moment division")


if __name__ == "__main__":
    main()
