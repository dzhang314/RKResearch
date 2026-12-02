#!/usr/bin/env python3
"""Exact integer polynomial identities for the quiet-living quartic gate."""
from argparse import ArgumentParser
import json
from math import gcd, lcm
from pathlib import Path

import sympy as s
from sympy.polys.matrices import DomainMatrix

Z, x, y = s.symbols("Z x y")
J5 = 462*Z**5-1260*Z**4+1260*Z**3-560*Z**2+105*Z-6
J6 = 1716*Z**6-5544*Z**5+6930*Z**4-4200*Z**3+1260*Z**2-168*Z+7


def prim(p):
    denominator, integral = p.clear_denoms()
    content, primitive = integral.primitive()
    scale = s.Rational(content, denominator)
    assert scale and p.as_expr() == (scale*primitive).as_expr()
    return primitive, scale


def summand_data():
    H = J6*J5.subs(Z, y)-J5*J6.subs(Z, y)
    F, remainder = s.div(H, Z-y, Z)
    assert remainder == 0
    f = F.subs(Z, x)
    P, remainder = s.div(F-f, Z-x, Z)
    assert remainder == 0
    A = s.Poly(P,Z)
    assert A.degree() == 4
    forward = sum(A.nth(k)*x**k/s.Integer(k+2) for k in range(5))
    backward = sum(A.nth(k)*sum(y**i for i in range(k+1))/s.Integer(k+1)
                   for k in range(5))
    return tuple(prim(s.Poly(a,x,y,domain=s.QQ)) for a in [f,forward,backward])


def cleared_partner(f, g):
    """Solve the polynomial coefficient system fraction-free over ZZ[x]."""
    ring = s.ZZ.poly_ring(x)
    F, G = [s.Poly(a.as_expr(),y,domain=ring) for a in (f,g)]
    m, n = F.degree(), G.degree()
    size = m+n
    rows = [[F.nth(k-i) if k>=i else 0 for i in range(n)]
            +[G.nth(k-i) if k>=i else 0 for i in range(m)] for k in range(size)]
    matrix = DomainMatrix.from_list_sympy(size,size,rows).convert_to(ring)
    rhs = DomainMatrix.from_list_sympy(size,1,[[1]]+[[0]]*(size-1)).convert_to(ring)
    coefficients, denominator = matrix.solve_den(rhs,method="rref")
    a = list(coefficients.to_Matrix())
    U = s.Poly(sum(a[i]*y**i for i in range(n)),x,y,domain=s.ZZ)
    V = s.Poly(sum(a[n+i]*y**i for i in range(m)),x,y,domain=s.ZZ)
    N = s.Poly(ring.to_sympy(denominator),x,domain=s.ZZ)
    common = gcd(*(int(c) for w in [U,V,N] for c in w.coeffs()))
    U,V,N = [w.exquo_ground(common) for w in (U,V,N)]
    assert U*f+V*g==N.as_expr()
    assert N.degree()==40
    return U,V,N


def const_bezout(f,g):
    h,k,d = s.gcdex(f.set_domain(s.QQ),g.set_domain(s.QQ))
    assert d.is_one
    a = lcm(*(int(c.q) for w in (h,k) for c in w.coeffs()))
    H,K = [(a*w).set_domain(s.ZZ) for w in (h,k)]
    assert (H*f+K*g == a) and a != 0
    return H,K,a


def taped(p):
    if len(p.gens)==1:
        return [int(p.nth(i)) for i in range(p.degree()+1)]
    tape=[]
    for j in range(int(p.degree(y))+1):
        row=[int(p.nth(i,j)) for i in range(int(p.degree(x))+1)]
        while row and not row[-1]:
            row.pop()
        tape.append(row)
    return tape


def make():
    (f,sf),(p,sp),(q,sq)=summand_data()
    assert [a.degree_list() for a in [f,p,q]] == [(5,5),(4,5),(4,9)]
    A,B,N=cleared_partner(f,p)
    C,D,M=cleared_partner(f,q)
    U,V,d=const_bezout(N,M)
    f1=s.Poly(f.as_expr().subs(y,1),x,domain=s.ZZ)
    p1=s.Poly(p.as_expr().subs(y,1),x,domain=s.ZZ)
    U1,V1,d1=const_bezout(f1,p1)
    assert (f1.degree(),p1.degree())==(5,4)
    print("original equation bidegrees (5,5), (4,5), (4,9); special y=1 degrees 5 and 4")
    print("two exact integer bivariate identities after fraction-free solve: denominator degrees",N.degree(),M.degree())
    print("both integer Bézout combinations have nonzero constants; digits",
          len(str(abs(d))),len(str(abs(d1))))
    return {k:taped(w) for k,w in dict(f=f,forward=p,backward=q,
            first_f=A,first_forward=B,first_norm=N,second_f=C,second_backward=D,second_norm=M,
            norms_left=U,norms_right=V,one_f=f1,one_forward=p1,one_left=U1,one_right=V1).items()} | {
            "unit":int(d),"one_unit":int(d1),
            "input_scales":[[int(g.p),int(g.q)] for g in (sf,sp,sq)]}


if __name__=="__main__":
    ap=ArgumentParser()
    ap.add_argument("--emit",action="store_true")
    opt=ap.parse_args()
    cert=Path(__file__).with_name("certificate.json")
    data=json.dumps(make(),sort_keys=True,separators=(",",":"))+"\n"
    if opt.emit:
        cert.write_text(data)
    else:
        assert cert.read_text()==data
        print("exact coefficient tape is reproduced byte for byte")
