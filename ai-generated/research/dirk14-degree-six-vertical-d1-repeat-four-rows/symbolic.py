"""Exact vertical first-copy/exterior/return fourth scalar/mark square."""
from sympy import Rational as Q, cancel, factor, integrate, symbols, sympify

r,t,z,h=symbols("r t z h")
C=(t-1)*(t-r)
J=lambda p,v:integrate(p,(t,0,v))
hy,hx=(1-3*r)/6,r*r*(r-3)/6


def interp(u,v):
    return cancel(((r-t)*u+(t-1)*v)/(r-1))


def act(p,z):
    z=sympify(z)
    b=(z*z/2-z)/(r-1)
    return cancel(z*p.subs(t,1)+b*(p.subs(t,r)-p.subs(t,1)))


L=interp(hy,hx)
T=interp((act(t**3,1)-Q(1,4))/hy,(act(t**3,r)-r**4/4)/hx)
R=interp(act(L,1)/hy,act(L,r)/hx)
p=J((t-z)*C,z)
q=factor(T.subs(t,z)-1-r-z)
b1=3*r*r*z+r*r-14*r*z+r+3*z
assert cancel(q+b1/(2*(r-3)*(3*r-1)))==0
mark=J(L,z)+(h-L.subs(t,z))*(J(C,z)+h)/C.subs(t,z)-h*R.subs(t,z)
expected=z*z*(z-r)*(z-1)*((r*r-6*r+1)*z+2*r*(r+1))**2/(4*b1*b1)
assert cancel(mark.subs(h,-p/q)-expected)==0
k=Q(-101,46)
w=cancel(-2*r*(r+1)/(r*r-6*r+1)).subs(r,k)
assert w!=0 and w!=1 and w!=k and q.subs({r:k,z:w})!=0
print("Exact quotient fourth square on the two genuine pooled H heights, with live separated selected root and divisor.")
