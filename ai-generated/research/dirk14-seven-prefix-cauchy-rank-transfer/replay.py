"""Exact scalar part of the physical rank-transfer obstruction."""
from sympy import Rational as Q, symbols, expand, cancel, integrate, factor
X,t,rho=symbols("X t rho")
W=X**2*(X-1)**2
def J(f):return integrate(expand(f),(X,0,1))
def ev(f):return f.subs(X,t)
def I(f):return J(cancel((f-ev(f))/(X-t)))
u=Q(1,2)-t
m=J(W)
assert m==Q(1,30) and J(X*W)==m/2
F=[(X-t)**j*W for j in range(3)]
p=[rho*ev(f)-I(f) for f in F]
e=[rho*ev(f.diff(X))-I(f.diff(X))for f in F]
assert expand(p[1]+m)==0
assert expand(p[2]+u*m)==0
assert expand(e[2]+m)==0
assert expand(e[1]-p[0])==0
w=ev(W); dw=ev(W.diff(X))
assert expand((I(W)*dw-I(W.diff(X))*w)*u**2-m*dw*u+m*w+t*(t-1)/120)==0
print("exact three-dimensional divided-difference proportion: only apparent roots 0 and 1")
for x,sgn in [(0,1),(1,-1)]:
    f=[W*(X-x)**k for k in [1,2]]
    p=[J(cancel(v/(X-x)))for v in f]
    e=[J(cancel(v/(X-x)**2))for v in f]
    assert all(J(cancel(v.diff(X)/(X-x)))==w for v,w in zip(f,e))
    assert [a/b for a,b in zip(e,p)]==[sgn*Q(5,2),sgn*Q(2)]
print("both endpoint finite ratios disagree, including an arbitrary coincident copy weight")
