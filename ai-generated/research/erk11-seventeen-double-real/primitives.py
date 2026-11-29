"""Rational polynomial and chronological linear-system primitives."""
from fractions import Fraction as Rat
from math import factorial,prod
from pathlib import Path
import json
H=json.loads(Path(__file__).with_name('head.json').read_text())
def polynomial(roots,Q):
 p=[Q(1)]
 for x in roots:p=[-x*p[0]]+[p[i-1]-x*p[i]for i in range(1,len(p))]+[p[-1]]
 return p
def ev(p,x):
 z=p[-1]
 for a in p[-2::-1]:z=a+x*z
 return z
def deriv(p,Q):return [Q(i)*p[i]for i in range(1,len(p))]
def cardinal(target,n,Q):
 return sum((v*Q(factorial(i),factorial(i+n+1))for i,v in enumerate(target)),Q(0))
def lift(t,Q):a=Rat(t);return Q(a.numerator,a.denominator)
def coefficient(h,w,Q):
 def cc(p):return ev([lift(v,Q) for v in p],w)
 return cc(h[0])/cc(h[1])
def linear(M,b,Q):
 # Chronological receiver coordinates, chosen with the unswapped clock order.
 a=[v.copy()+[c]for v,c in zip(M,b)];n=len(a)
 for j in range(n):
  for i in range(j+1,n):
   s=a[i][j]/a[j][j]
   for k in range(j+1,n+1):a[i][k]=a[i][k]-s*a[j][k]
 out=[Q(0)]*n
 for i in range(n-1,-1,-1):out[i]=(a[i][-1]-sum((a[i][j]*out[j]for j in range(i+1,n)),Q(0)))/a[i][i]
 return out
