"""Exact one-dirty cancellation, including a late numerical dirty alias."""
import sympy as S
p,q,d = S.symbols("p q d")
g=d**3/6
hp=d**2*p**3/(36*(p-d))
alpha=3*(p-d)*(p-2*d)/d**2
assert S.cancel(hp*(d*(d-p)*(d-q)/g-alpha)-p**3*(2*q-p)/12)==0
# No division by q-d occurs in the physical second-head read.
g1,g2,b1,b2,mu,D,C,X,T=S.symbols("g1 g2 b1 b2 mu D C X T")
assert S.expand((mu*D-b1*C)*g2+b1*C*g1-mu*(D-C)*g2-C*(b1*g1+(mu-b1)*g2))==0
print("one-dirty second-head scalar and grouped late-head weight cancellation verified exactly")
