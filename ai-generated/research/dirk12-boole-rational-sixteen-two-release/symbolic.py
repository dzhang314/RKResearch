"""Exact moving-clock roots when the moved clock is in the first three bodies."""
from collections import Counter
from functools import cache
from itertools import combinations,permutations
from fractions import Fraction as Q
from math import prod, gcd, factorial
from pathlib import Path
from sys import argv
import json
from sympy.polys.fields import field
from sympy.polys.domains import QQ
K,t=field('t',QQ)
f=lambda a:K(a.numerator)/a.denominator
def integr(v):
 return sum(q/Q(i+1) for i,q in enumerate(v))
def depth3(ys,hs):
 a,b,c=ys; h=hs[2]
 m=(c**2/2,c**3/3+h,c**4/4+3*c*h/2)
 q=K.zero
 for i in range(3):
  j,l=[j for j in range(3) if j!=i]
  yi,yj,yl=ys[i],ys[j],ys[l]
  q+=(hs[i]/yi)*(yj*yl*m[0]-(yj+yl)*m[1]+m[2])/((yi-yj)*(yi-yl))
 return q-c*h/2
def roots(q):
 if not q:return None
 F=q.numer
 fac=F.factor_list()[1]
 rr=set()
 for p,e in fac:
  if p.degree()==1:rr.add(-Q(str(p.get((0,),0)))/Q(str(p[(1,)])))
 return rr
