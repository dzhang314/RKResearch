#!/usr/bin/env python3
"""Full fixed-root fields for a shared marker at the third physical stage."""
from pathlib import Path
import importlib.util
import sympy as s
from flint import nmod_poly
q=Path(__file__).resolve().parent.parent/'erk12-late-surplus-two-three-z3-row-rank'/'check.py'
spec=importlib.util.spec_from_file_location('old',q);old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old);data=old.original_polynomials()
t,z=s.symbols('t z')
D=lambda X:132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
L=(z-1)*z**2*(3*z**2-15*z+20)*D(2*t)-8*D(z*t)
cases=[(2*t-1,3,41,34,21),(66*t**4-132*t**3+84*t**2-18*t+1,12,43,18,9)]
assert s.expand(D(t)-cases[0][0]*cases[1][0])==0
for f,deg,p,zr,tr in cases:
    assert s.Poly(f,t).is_irreducible
    h,rem=s.div(s.rem(L,f,t),(z-1)*(z-2),z);assert s.expand(rem)==0
    G=s.Poly(s.resultant(f,h,t),z).clear_denoms()[1].primitive()[1];assert G.degree()==deg and G.is_irreducible
    def n(g,v): return nmod_poly([int(a) for a in reversed(s.Poly(g,v).all_coeffs())],p)
    H=n(G.as_expr(),z);assert H.degree()==deg and not H(zr) and H.derivative()(zr)
    ff=n(f,t);gg=n(h.subs(z,zr),t);k=ff.gcd(gg)
    assert ff.degree()==s.degree(f,t) and k.degree()==1 and int(-k[0]/k[1])==tr
    ff=old.specialize(data['fr'],1,[zr,0,tr,0],p);gg=old.specialize(data['R3'],1,[zr,0,tr,0],p)
    assert (ff.degree(),gg.degree(),ff.gcd(gg).degree())==(4,18,0)
    print(f'fixed t degree {s.degree(f,t)}; whole irreducible z field degree {deg}; simple place {p}: z={zr},t={tr}; original r degrees 4,18, gcd 1')
print('shared marker at the original third-stage clock is impossible throughout this (2,3) chart')
