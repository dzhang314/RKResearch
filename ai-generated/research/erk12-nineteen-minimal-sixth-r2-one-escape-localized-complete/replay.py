"""Exact identities for the localized ERK12 literal inlet."""
from sympy import Poly, cancel, integrate, resultant, symbols

z, p, u, t, a = symbols("z p u t a")
a18 = (3*t-p)/(t*(p-3*u))
l = 1/t + 3*(z-t)/(t*(p-3*u))
q = -(p*p*z-2*p*t*u-p*t*z-p*u*z+3*t*u*z)/(3*t*(p-3*u))

def same(lhs, rhs):
    assert cancel(lhs-rhs) == 0, (lhs, rhs)

same(q.subs(z,t), (t-p)/3)
same(q.subs(z,u), -a18*u*(u-p)/3)
same(q.subs(z,p), -p*(p-t)*(p-u)/(3*t*(p-3*u)))
same(q.subs(z,0), 2*p*u/(3*(p-3*u)))
same(l.subs(z,t), 1/t)
same(l.subs(z,u), -a18)
same(integrate((a-p)*(a-p/3),(a,0,z)), z*(z-p)**2/3)
same(integrate(a-p,(a,0,z)), z**2/2-p*z)
d = p/(p-3*u)
r = t/2 + (z-t)*(-d*(u-t)-a18*u**2/2-t/2)/(u-t)
same(2*r+2*d*(z-t)-z, p*u*(z-t)/(t*(p-3*u)))
r_active = -3*q/(z*(z-p))
v = (z-p)*(r_active*(z-p/3)+1-p/(3*t))
w = (z-p)*(r_active+l)
same(v, 2*p*p*(z-t)*(z-u)/(3*t*z*(p-3*u)))
same(w/v, 3*(-2*p+3*z)/(2*p*p))
same(w/v-3*(z/2-p)/(z-p)**2,
     3*z*(3*z*z-8*p*z+6*p*p)/(2*p*p*(z-p)**2))
same(3*(3*z*z-8*p*z+6*p*p), (3*z-4*p)**2+2*p*p)

def d5(x):
    return 132*x**5-330*x**4+300*x**3-120*x**2+20*x-1

for j in range(5):
    same(integrate(z*(1-z)*d5(z)*z**j,(z,0,1)), 0)
quot = cancel((d5(z)-d5(a))/(z-a))
assert Poly(quot,z).degree() == 4
n = 660*a**4-1210*a**3+730*a**2-161*a+10
same(integrate(z*quot,(z,0,1)), n/10)
assert resultant(d5(a),n,a) == 6060671232
dmod, nmod = Poly(d5(a),a,modulus=13), Poly(n,a,modulus=13)
assert (dmod.degree(),nmod.degree()) == (5,4)
bez = (4*a*a-a-2)*d5(a)+(-6*a**3-a*a-2*a-4)*n
assert Poly(bez-1,a,modulus=13).is_zero
print("Exact inlet, positive quadratic, and fixed unit primitive checks passed.")
