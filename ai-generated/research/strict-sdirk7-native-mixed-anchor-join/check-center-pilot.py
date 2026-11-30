#!/usr/bin/env python3
"""Compact exact center-unit pilot on the actual degree-30 spacing fiber."""
import ast
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import re
import sys

import sympy as s


def main(parent):
    spec = spec_from_file_location("earlier_projection",parent/"check-mixed-finite-fibers.py")
    data = module_from_spec(spec)
    spec.loader.exec_module(data)
    z,v,beta,advance = data.z,data.v,data.beta,data.advance
    H = (1,-2,s.Rational(1,2))
    K = (v*v*(v-1),-v*(v-2)*(2*v-1),(v-2)*(v-1)**2/2)
    A = s.Matrix([-v*v*(2*v-1),z*v*(v-1)**2/2,
                -z*z*(v-2)*(v-1)*(2*v-1)/2,z**3*(v-2)*(2*v*v-6*v+3)/2])
    B = s.Matrix([[6300,12600,1260,105],[12600,24480,2340,180],
                  [1260,2340,210,15],[105,180,15,1]])
    Z = s.Matrix([-2,z/2,-z*z,z**3])
    q,g = data.coeffs(5040*beta(advance(H),advance(K))),data.coeffs(2*(Z.T*B*A)[0])
    C = lambda i,j:q[i]*g[j]-q[j]*g[i]
    integral = lambda p:s.Poly(p,z,domain=s.ZZ)
    Delta = integral((C(3,0)+C(2,1))*C(3,2)-C(3,1)**2)
    N = integral(C(3,1)*C(3,0)-C(3,2)*C(2,0))
    T = data.coeffs(720*beta(H,advance(K)))
    raw = sum((integral(T[j])*N**j*Delta**(3-j) for j in range(4)),integral(0))
    lean = (parent/"SDIRKSevenMixedProjection.lean").read_text()
    got = re.search(r"def mixedFactor30Coeffs : List ℤ :=\s*(\[[^\]]*\])",lean,re.S)
    assert got is not None
    F = integral(sum(c*z**i for i,c in enumerate(ast.literal_eval(got.group(1)))))
    assert (F.degree(),F.LC(),Delta.degree(),N.degree(),raw.degree())==(30,11,24,24,75)
    quotient,remainder = raw.pdiv(F)
    assert raw*(11**46) == F*quotient+remainder
    content,primitive = remainder.primitive()
    assert primitive.degree() == 29
    assert content%13 != 0

    residue = lambda p:s.Poly(p.as_expr(),z,modulus=13)
    f,p,d = map(residue,(F,primitive,Delta))
    assert (f.degree(),p.degree(),d.degree()) == (30,29,24)
    assert s.gcd(f,d).degree() == 0
    u,w,gcd = f.gcdex(p)
    assert gcd.is_one and u*f+w*p==1
    print("720*Delta^3*T has degree 75; exact 11^46 pseudo-remainder has primitive degree 29")
    print("mod 13: content and leading degrees survive; explicit residue Bezout passes")


if __name__ == "__main__":
    directory = (Path(sys.argv[1]) if len(sys.argv)>1 else
                 Path(__file__).resolve().parent.parent/"strict-sdirk7-native-mixed-projection")
    main(directory)
