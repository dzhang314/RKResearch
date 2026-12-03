"""Exact scalar factor for the surviving q7,u8, pole-pair 8/9 branch."""
import sympy as s

x, z, r, v = s.symbols("x z r v")
P = 3*z*z - 15*z + 20
S5 = lambda X: -(X*(z-2)**2 + z*z - 7*z + 12)/P
Sv = lambda X: 3 + 3*(X-2)*(z-2)**2/P

def integ(poly):
    return sum(c*x**(k+1)/(k+1)
               for (k,), c in s.Poly(s.expand(poly), x).terms())

E1 = x*(x-2)*(x-z)*(x-r)
Er = x*(x-1)*(x-2)*(x-z)
E = (x-1)*E1
H = -integ(E1) + (v/r)*integ(Er) - 3*(r-1)*integ(E)
assert s.cancel(s.diff(Sv(x),x)+3*s.diff(S5(x),x)) == 0
rval = (z-2)*(3*z-5)/(2*z-5)
vval = s.factor((r-5*r*(r-1)*(Sv(r)-z-2)).subs(r,rval))
assert s.cancel((S5(r)+(3+z+r)/5).subs(r,rval)) == 0
assert s.cancel((Sv(r)-z-2-1/(5*(r-1))+v/(5*r*(r-1))).subs({r:rval,v:vval})) == 0
assert s.discriminant(P,z) == -15
assert s.discriminant(3*z*z-13*z+15,z) == -11
assert s.cancel(rval-1-(3*z*z-13*z+15)/(2*z-5)) == 0
expected = -(rval-1)*x*x*(x-2)**2*(x-z)**2/2
assert s.cancel(H.subs({r:rval,v:vval})-expected) == 0
print("third-clean primitive = -(r-1) X^2 (X-2)^2 (X-z)^2 / 2")
