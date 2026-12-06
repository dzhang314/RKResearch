"""Exact integer-grid I-controller decisions without floating tuning."""
import gmpy2 as G
from gmpy2 import mpq as Q
from functools import cache

def round_even(x):
 x=Q(x);a,r=divmod(int(x.numerator),int(x.denominator));b=int(x.denominator)
 return a+int(2*r>b or (2*r==b and a%2==1))

@cache
def limits(p):
 m=2*(p+1);return m,Q(2,9)**m,Q(50,9)**m

def verify_candidate(n,h,r,m):
 # x=(9h/10)*r^(1/m) is interior to the clamp.
 # Exact comparisons with the two nearest-even cell boundaries.
 L=Q(5*(2*n-1),9*h);U=Q(5*(2*n+1),9*h)
 a=L**m if L>0 else Q(0);b=U**m
 return (r>a or (r==a and n%2==0))and(r<b or(r==b and n%2==0))

def next_ticks(h,e2,tol2,p,stats=None):
 assert h>=1 and e2>=0 and tol2>0
 if not e2:return 5*h
 r=tol2/e2;m,lo,hi=limits(p)
 if r<=lo:return max(1,round_even(Q(h,5)))
 if r>=hi:return 5*h
 if stats is not None:stats['interior']+=1
 with G.context(precision=128):
  x=G.mpfr(Q(9*h,10))*G.rootn(G.mpfr(r),m);n=int(G.rint(x))
 if not verify_candidate(n,h,r,m):
  # Independent exact fallback; find the smallest nearest-even upper cell.
  if stats is not None:stats['fallback']+=1
  a,b=0,5*h+1
  while a<b:
   j=(a+b)//2;v=Q(5*(2*j+1),9*h)**m
   # x<=j+1/2, except an exact tie belongs to the next cell if j odd.
   if r<v or(r==v and j%2==0):b=j
   else:a=j+1
  n=a
 assert verify_candidate(n,h,r,m)
 return max(1,n)

def sq(v,d):
 return sum(Q(x)*Q(x)for x in v[:d])/d

def err2(full,a,b,p,d):
 # Subtraction and addition of represented increments are exact for
 # estimator formation. This does not remove stage or RHS arithmetic.
 return sq((tuple(Q(x)+Q(y)-Q(z)for x,y,z in zip(a,b,full))),d)/(2**p-1)**2

def state_err2(a,b,p,d):
 return sq(tuple(Q(x)-Q(y)for x,y in zip(a,b)),d)/(2**p-1)**2
