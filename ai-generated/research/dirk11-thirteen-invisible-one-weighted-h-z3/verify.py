"""Exact arithmetic for the one-weighted-h normalized z=3 closure."""
import sympy as S
from itertools import product
X,x,u=S.symbols("X x u", nonzero=True)
Q=X*(X-x)*(X-u)
F=S.integrate(Q,X)
J=S.integrate(X*Q,X)
assert S.expand(F.subs(X,x)-x**3*(2*u-x)/12)==0
assert S.expand(F.subs(u,x/2)-X**2*(X-x)**2/4)==0
assert S.expand(J.subs({X:x,u:x/2})+x**5/120)==0

g1,g2,g3,c,d=S.symbols("g1 g2 g3 c d")
nodes=[0,g1,g2,g3]
weights=[1/S.prod(t-q for j,q in enumerate(nodes) if i!=j) for i,t in enumerate(nodes)]
replay=lambda f:S.cancel(sum(w*f.subs(X,t) for t,w in zip(nodes,weights)))
assert [replay(X**k) for k in range(4)]==[0,0,0,1]
assert replay(X*(X*X-c*X)/d)==1/d

h1,h2,b1=S.symbols("h1 h2 b1", nonzero=True)
b2=-b1*h1/h2
assert S.expand(b1*h1+b2*h2)==0
assert S.expand(b1*h1**2+b2*h2**2)==b1*h1**2-b1*h1*h2

# Remove the physical opposite pair as (6/x³)G. Check the exact
# coefficients of the genuine G component in each corrected error.
lam=6/x**3
old=[0,1,3*x/2]
assert [S.cancel(old[k-1]-lam*x**k*x/2+lam*x**(k+1)/(k+1))
        for k in (1,2,3)]==[0,0,0]

# One ordinary representative at an interior sigma may already be
# counted. A two-live pair cancels and then needs a pure representative
# if there is ordinary mass there. At endpoints, O/T is already pure.
cases=[]
for ordinary,m in product((False,True),(2,3,4)):
    used = m if (m==2 or not ordinary) else m-1
    if 3+1+used<=6:cases.append((ordinary,m))
assert cases==[(False,2),(True,2),(True,3)]
print("Exact Vandermonde gh read, pair cancellation, primitive square, and all k=1,2,3 G-mask coefficients")
print("Exact z=3 charged sigma footprints: equal-h pair (off/interior), or three distinct weighted h at live interior")
