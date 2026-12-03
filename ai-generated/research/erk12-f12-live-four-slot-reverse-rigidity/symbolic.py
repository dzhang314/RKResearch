"""Exact check of the four-site rigidity determinant, with the true three values."""
import sympy as s

X,b,u,w=s.symbols("X b u w")
a=-s.Rational(1,2)-b
f=s.factor
def P(x):return a/2+b*x/3
def L(x):
    v1=P(1)/(a+b)
    vu=u*P(u)/(a+b*u)
    return f(v1+(vu-v1)*(x-1)/(u-1))
k=b*a**2/(3*(a+b*u))
assert f(X*P(X)-(a+b*X)*L(X)-k*(X-1)*(X-u))==0
ew=f(w*w*P(w)/L(w))
lam=f(L(w)/k)
assert f((ew-a*w-b*w*w)*lam - w*(w-u)*(w-1))==0
nodes=[s.Integer(1),u,w];es=[-s.Rational(1,2),u*(a+b*u),ew]
def p1(x):return (u+lam*a)/2+(-u-1+lam*b)*x/3+x*x/4
def p2(x):return w*a/2+(w*b-a)*x/3-b*x*x/4
def quad(p):
    return f(sum((-v*v*p(v)/e)*s.prod((X-h)/(v-h) for h in nodes if h!=v)
                 for v,e in zip(nodes,es,strict=True)))
g1=quad(p1);g2=quad(p2)
for g,p in ((g1,p1),(g2,p2)):
    for h,e in zip(nodes,es,strict=True):
        assert f(h*h*p(h)+e*g.subs(X,h))==0
D=f(p1(X)*g2-p2(X)*g1)
assert f(D-a*(X-1)*(X-u)*(X-w)**2/(24*P(w)))==0
print("Three original nonzero-site interpolation values on each of the two actual null inputs checked exactly.")
print("Four-site determinant: a (X-1)(X-u)(X-w)^2 / (24 P(w)); P(w) = a/2 + b w/3.")
# Verify the two singular affine actions in polynomial rings before triangular cancellation.
E=s.symbols("E")
assert f(E*(X-1)/2+(X**2/2+E)/2-X*(E+X/2)/2)==0
assert f((X**3/3+E*2*X/3)/2-X*(E+X**2/2)/3)==0
print("On the two special lines: (e+t/2)M=(t/2)(e+t/2), (e+t^2/2)M=(t/3)(e+t^2/2).")
