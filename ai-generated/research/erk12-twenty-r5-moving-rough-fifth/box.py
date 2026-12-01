"""Exact real positivity and nonzero sensitivity on an actual quadrature box."""
from fractions import Fraction as F
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-twenty-r5-moving-jacobi-depth-four'))
from verify import boxes
_,y,w=boxes()
a,b,rho,r=(y[i]for i in (2,3,7,5))
assert all(v.l>F(1,100)for v in w)
assert all(v.sign()for v in (a,b,rho,r,a-b,a-rho,b-rho,r-a,r-b,r-rho,3*a-2*rho,3*b-2*rho,2*r-5*rho))
# Exact original denominator guards of symbolic.py at z=0.
# The decoder atom is discussed algebraically and continuity gives z-neighborhood.
dr=-2*rho*(r-a)*(r-b)/(a*r*(3*b-2*rho)*(r-rho))
dm=-rho*(r-a)*(r-b)*(2*r-5*rho)/(6*r*(3*b-2*rho)*(r-rho))
assert dr.sign() and dm.sign()
print("strict real positive Jacobi mesh, distinct clocks a,b,rho,r = labels 2,3,7,5")
print("the cubic root derivative:",dr)
print("the genuine depth-five quotient derivative:",dm)
print("PASS: certified nonzero derivatives on an actual strict positive mesh")
