#!/usr/bin/env python3
"""Literal first off donor degree and raw erased-third scalar gate."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sympy as S
from flint import nmod_poly

here=Path(__file__).resolve().parent.parent
pins={
    "dirk14-degree-seven-five-shared-first-off-timing":
        "e5200c7fd35ac57b6aa10b159d5ab6fcf9d04cf15268fbd512c156cea24f979f",
    "dirk14-degree-seven-five-shared-fifth-free-cap":
        "cd42273b1797b46fa6dbf14e1ec471eda79c8237f27bc2d494a0172ff0ae592f",
}
for name,sha in pins.items():
    assert sha256((here/name/"SHA256SUMS").read_bytes()).hexdigest()==sha
p=1237
x=S.Symbol("X")
R=[184,435,507,731,803,1054]
J=S.Poly(S.jacobi(6,1,1,2*x-1),x,modulus=p).monic()
assert S.isprime(p) and 0 not in R and 1 not in R and len(set(R))==6
assert J==S.Poly(S.prod(x-z for z in R),x,modulus=p)
n=0
for r in R:
    for V in combinations([s for s in [1]+R if s!=r],3):
        P=nmod_poly([0,1],p)*nmod_poly([-r,1],p)
        for s in V:
            P*=nmod_poly([-s,1],p)
        L=sum(int(a)*r**(j+1)*pow(j+1,-1,p)
              for j,a in enumerate(P.coeffs()))%p
        assert P.degree()==5 and L!=0
        n+=1
assert n==120
print("All 120 literal first-off donor hulls have nonzero degree-five primitive.")
t,z,h=S.symbols("t z h")
base=x*(x-1)*(x-t)
assert S.integrate(base,(x,0,t)).expand()==S.expand(t**3*(2-t)/12)
q=1+t-t**3*(2-t)/(12*h)
k=S.Rational(3,2)+(z-1)*(q-S.Rational(3,2))/(t-1)
RHS=t**3*(2-t)*(z-1)-12*(t-S.Rational(1,2))*(z-t)*h
assert S.cancel(12*h*(t-1)*(k-(1+t))+RHS)==0
print("The actual erased-third affine cubic condition has the checked undivided form.")
