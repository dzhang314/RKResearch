"""Exact physical6/7 algebra; no clock specialization or numerical root test."""
from sympy import Rational as Q, cancel, symbols

t, z, y, x, v, V6, V7, lam = symbols("t z y x v V6 V7 lam")
p = 2*t
v3 = -lam*t*t/4

def phi(c):
    return c*(c-t)*(c-p)

def Vfit(c):
    return -c*c*(c-p)/t**3

def m0(c, V):
    return c*c*(c/3-t)/t+(Q(8, 3)*t*t-2*t*c)*V

def W(c):
    return c**5/5-3*t*c**4/4+2*t*t*c**3/3

def T2(c):
    return t**3*(26*t*t-45*t*c+12*c*c)/60

def B(c, V):
    return (c-p)*(c*c*(c-p)+t**3*V)

def ac2(c, V):
    return c**3/3+(-2+4*t/(3*lam))*v3*V

def ac3(c, V):
    return c**4/4+(-2*lam+(p-c)*t/lam)*v3*V

alpha0 = -2*(lam-t)*(lam-p)/lam
alpha1 = 2*(v3/t)*(lam-p)/lam
d6 = (z-p)*v3*Vfit(z)-(v3/t)*z*(z-p)
assert cancel(d6-lam*(z-t)*phi(z)/(4*t)) == 0
assert cancel(ac3(x,v)-(t+p)*ac2(x,v)+t*p*x*x/2-alpha0*v3*v-B(x,v)/4) == 0
assert cancel(p*(t-x)*v+(ac2(x,v)-p*x*x/2)/t+alpha1*v-m0(x,v)) == 0
gamma = -t**3/5
assert cancel(W(p)/(4*t*t/3)-gamma) == 0
assert cancel(T2(p)-W(p)) == cancel(T2(t)+W(t)) == 0
assert cancel(W(x)+v*T2(x)+gamma*m0(x,v)-(4*x+t)*B(x,v)/20) == 0
assert cancel(W(z)+Vfit(z)*T2(z)+gamma*m0(z,Vfit(z))) == 0
M7 = m0(y,V7)-(z-t)*B(y,V7)/(4*t**3)
assert cancel(W(y)+V7*T2(y)+gamma*M7-z*B(y,V7)/4-(y-z)*B(y,V7)/5) == 0
assert cancel((t-p)+t*t*(t-p)**2/t**3) == 0
print("Exact prefix advances, quadratic correction, and physical old7 factor verified.")
