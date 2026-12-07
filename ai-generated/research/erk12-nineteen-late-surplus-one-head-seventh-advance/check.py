"""Numerical one-head tail contradiction and four-active kernel transfer."""
import sympy as s
X,u,v=s.symbols('X u v');P=X*(X-u);Q=X*P
I=lambda f:s.integrate(f,X)
assert s.factor(I(P).subs(X,u))==-u**3/6
assert s.factor(I(Q).subs(X,u)-u*I(P).subs(X,u)/2)==0
assert s.expand(I(Q)-u*I(P)/2-X**2*(X-u)**2/4)==0
print('Actual compensated one-head tail: P and XP have proportional primitives at u, but their difference at distinct v equals v^2(v-u)^2/4. KA contained in W is impossible.')
# Four different localized h rows, marks through degree two have distinct four-site barycentric kernel.
a=s.symbols('a:4');w=[1/s.prod(a[i]-a[j] for j in range(4) if j!=i) for i in range(4)]
assert all(s.cancel(sum(w[i]*a[i]**d for i in range(4)))==0 for d in range(3))
assert s.cancel(sum(w[i]*a[i]**3 for i in range(4)))==1
print('Late-surplus q1: E7 must be E6+CE6+AE6 of dimension16; L4 is the exact KA-to-W kernel. With four h labels every local h advance spills, all local pairings nonzero by Vandermonde.')
