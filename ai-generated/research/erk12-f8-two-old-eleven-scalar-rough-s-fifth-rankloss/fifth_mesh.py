"""Degree-six cofactor interpolation for the original fifth-r mesh."""
from mesh import Q,R,J,X
from flint import fmpq_poly,arb,ctx
from sympy import Poly,Rational,Symbol
from itertools import permutations,combinations
from math import prod
from polys import ar

def det(m):
 n=len(m)
 return sum((-1)**sum(p[i]>p[j]for i in range(n)for j in range(i+1,n))*prod(m[i][p[i]]for i in range(n))for p in permutations(range(n)))
def fval(H,x):
 u=R(0)
 for v in reversed(list(H)):u=u*x+R(v)
 return u
