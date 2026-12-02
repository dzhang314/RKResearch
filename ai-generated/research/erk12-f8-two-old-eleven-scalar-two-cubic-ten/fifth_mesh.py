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
def refine(P,ll,rr,n=155):
 l,r=Q(ll),Q(rr)
 if l==r:return R(l)
 a,b=P(l),P(r);assert a*b<0
 for _ in range(n):
  m=(l+r)/2;s=P(m)
  if not s:return R(m)
  if s*a>0:l=m
  else:r=m
 return arb(R((l+r)/2),R((r-l)/2))
