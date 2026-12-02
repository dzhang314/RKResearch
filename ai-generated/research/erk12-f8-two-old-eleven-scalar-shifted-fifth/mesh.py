"""Exact quadratic t rank gate with one fixed rational extra label."""
from flint import fmpq,fmpq_poly,arb,ctx
from fractions import Fraction
from math import prod

def Q(x=0,y=1):
    p=Fraction(str(x).strip("()"))/Fraction(str(y).strip("()"))
    return fmpq(p.numerator,p.denominator)
def R(x=0,y=1):
    return arb(Q(x,y))
X=fmpq_poly([0,1])
J=lambda f,k=0:sum(v/(i+k+1)for i,v in enumerate(f))
