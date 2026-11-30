#!/usr/bin/env python3
"""Exact separate collision test on the actual degree-30 mixed charts."""

import ast
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from pathlib import Path
import re
import sys

import sympy as s

PARENT = Path(__file__).resolve().parent.parent / "strict-sdirk7-native-mixed-projection"


def main(parent):
    spec = spec_from_file_location("mixed_projection_companion", parent/"check-mixed-finite-fibers.py")
    prior = module_from_spec(spec)
    spec.loader.exec_module(prior)
    z,v,beta,advance = prior.z,prior.v,prior.beta,prior.advance
    data = (parent/"SDIRKSevenMixedProjection.lean").read_text()
    raw = re.search(r"def mixedFactor30Coeffs : List ℤ :=\s*(\[[^\]]*\])", data, re.S)
    assert raw is not None
    f = sum(a*z**i for i,a in enumerate(ast.literal_eval(raw.group(1))))

    prime = 13
    F = s.Poly(f,z,modulus=prime)
    assert F.degree() == 30
    assert sorted((p.degree(),e) for p,e in F.factor_list()[1]) == [(6,1),(12,1),(12,1)]

    def residue(x):
        return s.Poly.from_dict(
            {ex:int(c.p)*pow(int(c.q),-1,prime)%prime
             for ex,c in s.Poly(x,z,domain=s.QQ).terms()},z,modulus=prime
        ).rem(F)

    def mul(x,y):
        return (x*y).rem(F)

    def isunit(x):
        return s.gcd(x,F).degree() == 0

    def inv(x):
        assert isunit(x)
        return s.invert(x,F).rem(F)

    H = (1,-2,s.Rational(1,2))
    A = (v*v*(v-1),-v*(v-2)*(2*v-1),(v-2)*(v-1)**2/2)
    G = s.Matrix([
        [6300,12600,1260,105], [12600,24480,2340,180],
        [1260,2340,210,15], [105,180,15,1],
    ])
    phi = s.Matrix([-v*v*(2*v-1), z*v*(v-1)**2/2,
                    -z*z*(v-2)*(v-1)*(2*v-1)/2, z**3*(v-2)*(2*v*v-6*v+3)/2])
    Z = s.Matrix([-2,z/2,-z*z,z**3])
    qs = prior.coeffs(5040*beta(advance(H),advance(A)))
    gs = prior.coeffs(2*(Z.T*G*phi)[0])
    c = lambda i,j: qs[i]*gs[j]-qs[j]*gs[i]
    den = s.expand((c(3,0)+c(2,1))*c(3,2)-c(3,1)**2)
    receipt_data = Path(__file__).with_name("SDIRKSevenMixedMinorReceipt.lean").read_text()

    def receipt_poly(name):
        m = re.search(r"def "+name+r" : List Int :=\s*(\[[^\]]*\])",receipt_data,re.S)
        assert m is not None, name
        return sum(x*z**i for i,x in enumerate(ast.literal_eval(m.group(1))))

    assert receipt_poly("spectralList") == f
    assert receipt_poly("denList") == den
    assert s.Poly(den,z).degree() == 24
    assert s.Poly(den,z,modulus=prime).degree() == 24
    assert s.expand(receipt_poly("bezoutF")*f+receipt_poly("bezoutD")*den
                    -prime*receipt_poly("quotient")) == 1
    d = residue(den)
    n = residue(c(3,1)*c(3,0)-c(3,2)*c(2,0))
    spacing = mul(n,inv(d))

    def read_polynomial(expression):
        ev = residue(0)
        for coef in s.Poly(expression,v).all_coeffs():
            ev = mul(ev,spacing)+residue(coef)
        return ev

    assert read_polynomial(sum(qs[i]*v**i for i in range(4))).is_zero
    assert read_polynomial(sum(gs[i]*v**i for i in range(4))).is_zero
    zp = residue(z)
    T = read_polynomial(beta(H,advance(A)))
    L = read_polynomial(beta(H,advance(A),1))
    M = read_polynomial(beta(advance(H),A,1))
    a = mul(mul(zp,L),inv(T))
    c0 = mul(mul(zp,M),inv(T))
    fixed = [residue(1),a,c0,zp-1-2*spacing,zp-1-spacing,zp-1]
    assert all(isunit(x-y) for x,y in combinations(fixed,2))
    sum_failures = [(i,j) for i,j in combinations(range(6),2)
                    if not isunit(fixed[i]+fixed[j]-4)]
    # Degree-six nodal mean gives an independent double-hit exclusion even
    # if a sum happens to vanish after reducing at a residue component.
    def nodal_mean(nodes):
        coeff = [residue(1)]
        for t in nodes:
            old = coeff
            coeff = [-(mul(t,old[0]))] + [
                old[j-1]-mul(t,old[j]) for j in range(1,len(old))
            ] + [old[-1]]
        return sum((mul(mul(b,residue(z**j)),residue(s.Rational(1,j+1)))
                    for j,b in enumerate(coeff)),residue(0))

    assert isunit(nodal_mean(fixed))
    Kcoeff = [read_polynomial(x) for x in A]
    Gcoeff = [read_polynomial(x) for x in advance(A)]

    def evaluate(coeff,y):
        out = residue(0)
        for b in reversed(coeff):
            out = mul(out,y)+b
        return out

    K1 = evaluate(Kcoeff,residue(1))
    kappa = read_polynomial(1+2*v-v*v)
    ell_one = -evaluate(Gcoeff,residue(1))
    ell_two = -mul(evaluate(Gcoeff,residue(1)+spacing),inv(kappa))
    ell_slope = mul(ell_two-ell_one,inv(spacing))
    assert isunit(K1)

    # Each proposed variable hit leaves seven distinct label sites.
    # For a middle hit the three arithmetic rear positions are singletons.
    # For a rear hit pay the original fourth/first slope law at the
    # opposite center in place of the obscured arithmetic sample.
    for hit in range(1,6):
        other = residue(4)-fixed[hit]
        assert all(isunit(other-x) for x in fixed)
        all_sites = fixed+[other]
        used = [i for i in (3,4,5) if i != hit]
        if len(used) == 2:
            used.append(2)
        assert len(used) == 3 and hit not in used
        readings = []
        for index in used:
            x = fixed[index]
            y = zp-x
            W = nodal_mean(all_sites[:index]+all_sites[index+1:])
            if index == 2:
                ell = ell_one+mul(ell_slope,y-1)
                profile_value = -mul(mul(K1,evaluate(Gcoeff,y)),inv(ell))
            else:
                profile_value = evaluate(Kcoeff,y)
            readings.append(mul(W,profile_value))
        a0,a1,a2 = [fixed[i] for i in used]
        g0,g1,g2 = readings
        determinant = mul(a1-a0,g2-g0)-mul(a2-a0,g1-g0)
        assert isunit(determinant),hit
    assert not sum_failures
    print("full degree-(30,24) guard lists and integer Bezout receipt agree with the true projection")
    print("prime 13: T and all 15 fixed separations are units; six-site mean is a unit")
    print("all 15 fixed sums avoid four, and all five single-hit affine seed determinants are units")


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv)>1 else PARENT)
