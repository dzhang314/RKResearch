#!/usr/bin/env python3
"""Independent exact arithmetic for the active-origin cubic quotient."""
import argparse
import json
from math import lcm
from pathlib import Path

import sympy as s

Z, x, u = s.symbols("Z x u")
P = (Z**3+(u-s.Rational(12,7)*x)*Z**2+
     (s.Rational(6,7)*x*x-s.Rational(6,5)*x*u)*Z-
     s.Rational(4,35)*x**3+s.Rational(3,10)*x*x*u)
HEAD_ROWS = ((0,1,2,3),(0,1,2,4))
INNER_ROWS = ((0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4))
OUTER_ROWS = ((0,1,2,3),(0,1,2,4))


def unit_moment(k, poly):
    return s.expand(sum(a/s.Integer(n+k+2)
                        for (n,),a in s.Poly(poly,Z).terms()))


def scaled_matrix(poly, columns):
    rows=[[unit_moment(k,poly*col) for col in columns] for k in range(5)]
    scale=lcm(*(int(c.q) for a in rows for h in a
                for c in s.Poly(h,x,u,domain=s.QQ).coeffs()))
    assert scale>0
    M=s.Matrix([[s.expand(scale*h) for h in a] for a in rows])
    assert all(all(r.q==1 for r in s.Poly(h,x,u,domain=s.QQ).coeffs()) for h in M)
    return M,scale


def determinant(M, rows, *variables):
    return s.Poly(M[list(rows),:].det(method="domain-ge"),*variables,domain=s.ZZ)


def bezout(f,g):
    a,b,one=s.gcdex(f.set_domain(s.QQ),g.set_domain(s.QQ))
    assert one.is_one
    d=lcm(*(int(c.q) for h in (a,b) for c in h.coeffs()))
    A,B=[(d*h).set_domain(s.ZZ) for h in (a,b)]
    assert A*f+B*g==d and d
    return A,B,d


def tape(p):
    if len(p.gens)==1:
        return [int(p.nth(i)) for i in range(p.degree()+1)] if not p.is_zero else []
    return [tape(s.Poly(p.as_expr(),u).nth(i).as_poly(x,domain=s.ZZ))
            for i in range(p.degree(u)+1)] if not p.is_zero else []


def make():
    assert s.expand(P.subs(Z,x)-x**2*(7*u+2*x)/70)==0
    Hp,Lh=scaled_matrix(P.subs(u,-s.Rational(2,7)*x),[Z**i for i in range(4)])
    h=[determinant(Hp,r,x) for r in HEAD_ROWS]
    assert [(p.degree(),p.nth(0)!=0) for p in h]==[(12,True)]*2
    a1,b1,k1=bezout(*h)

    D,Ld=scaled_matrix(P,[(Z-x)*Z**i for i in range(3)])
    m=[determinant(D,r,x,u) for r in INNER_ROWS]
    assert [(p.degree(x),p.degree(u)) for p in m]==[(12,3)]*5
    C=s.Matrix([[s.Poly(w.as_expr(),u).nth(i) for i in range(4)] for w in m])
    O=[determinant(C,r,x) for r in OUTER_ROWS]
    reduced=[p.exquo(s.Poly(x*x,x,domain=s.ZZ)) for p in O]
    assert all(p.degree()==31 and p.nth(0)!=0 for p in reduced)
    a2,b2,k2=bezout(*reduced)

    print("head-root: exact two degree-12 determinants, no x powers removed")
    print("dormant-root: five exact cubic-u minors with degree 12 in x, no x powers removed")
    print("coefficient-row determinants: exact x^2 times two degree-31 polynomials")
    print("integer nonzero Bézout constants; digits",len(str(abs(k1))),len(str(abs(k2))))
    return dict(head_scale=int(Lh),dormant_scale=int(Ld),
        head_matrix=[[tape(s.Poly(Hp[i,j],x,domain=s.ZZ)) for j in range(4)] for i in range(5)],
        dormant_matrix=[[tape(s.Poly(D[i,j],x,u,domain=s.ZZ)) for j in range(3)] for i in range(5)],
        head_rows=HEAD_ROWS,inner_rows=INNER_ROWS,outer_rows=OUTER_ROWS,
        head_dets=list(map(tape,h)),inner_minors=list(map(tape,m)),
        outer_reduced=list(map(tape,reduced)),
        head_bezout=[tape(a1),tape(b1),int(k1)],
        outer_bezout=[tape(a2),tape(b2),int(k2)])


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--emit",action="store_true")
    parsed=ap.parse_args()
    data=json.dumps(make(),sort_keys=True,separators=(",",":"))+"\n"
    file=Path(__file__).with_name("certificate.json")
    if parsed.emit:
        file.write_text(data)
    else:
        assert file.read_text()==data
        print("exact coefficient tape is reproduced byte for byte")
