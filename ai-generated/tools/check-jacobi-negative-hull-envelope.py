"""Exact real-root envelope and Rolle capacities for negative Jacobi coupling.

The demo boxes are not a completed exclusion. Brackets are rational
Sturm isolations of all four corner polynomials; Bernstein coefficients
of their derivatives certify capacity of each connected candidate band.
"""
from fractions import Fraction as F
from math import comb
from functools import lru_cache
import sympy as s,itertools as it
D6=[F(1),F(0),-F(15,13),F(0),F(45,143),F(0),-F(5,429)]
D5=[F(1),F(0),-F(10,11),F(0),F(5,33),F(0)]
Z=s.symbols('Z')
def poly(t,d):
 T=[F(0)]*8
 for i,c in enumerate(D6):T[i]+=c;T[i+1]-=t*c
 for i,c in enumerate(D5):T[i+2]+=d*c
 return tuple(T)
def val(p,z):
 v=0
 for c in p:v=v*z+c
 return v
@lru_cache(None)
def brackets(t,d):
 p=poly(t,d)
 P=s.Poly.from_list([s.Rational(q.numerator,q.denominator) for q in p],Z)
 return [(F(a),F(b)) for (a,b),m in P.intervals(eps=s.Rational(1,2**36))]
def merge(q):
 out=[]
 for a,b in sorted(q):
  if a>b:continue
  if out and a<=out[-1][1]:out[-1]=(out[-1][0],max(b,out[-1][1]))
  else:out.append((a,b))
 return out
def der(p):return tuple((len(p)-i-1)*c for i,c in enumerate(p[:-1]))
def bern(p,a,b):
 n=len(p)-1
 c=[sum(p[n-k]*comb(k,j)*a**(k-j)*(b-a)**j for k in range(j,n+1)) for j in range(n+1)]
 return [sum(c[j]*F(comb(i,j),comb(n,j)) for j in range(i+1)) for i in range(n+1)]
def fixed_sign(ps,a,b):
 q=[x for p in ps for x in bern(p,a,b)]
 return min(q)>0 or max(q)<0
def cap(ps,a,b):
 for k in range(1,8):
  ps=[der(p) for p in ps]
  if fixed_sign(ps,a,b):return k
 return 7
def bands(box,lower=F(-1),upper=F(1)):
 a,b,c,d=box
 C=list(it.product((a,b),(c,d)));ps=[poly(*q) for q in C]
 br=merge((max(lower,x),min(upper,y)) for q in C for x,y in brackets(*q))
 out=br[:]
 cuts=[(lower,lower)]+br+[(upper,upper)]
 for x,y in zip(cuts,cuts[1:]):
  l,r=x[1],y[0]
  if l>=r:continue
  v=[val(p,(l+r)/2) for p in ps]
  if min(v)<=0<=max(v):out.append((l,r))
 return [(l,r,cap(ps,l,r)) for l,r in merge(out)]
def count_vectors(bs):
 for ns in it.product(*(range(min(7,n)+1) for _,_,n in bs)):
  if sum(ns)==7:yield ns
if __name__=='__main__':
 for b in [(F(0),F(1,128),F(1,128),F(1,64)),(F(1,4),F(9,32),F(1,128),F(1,64)),(F(0),F(1),F(0),F(16,91))]:
  bs=bands(b);print('box',tuple(map(float,b)),[(float(a),float(c),n) for a,c,n in bs],list(count_vectors(bs))[:10])
