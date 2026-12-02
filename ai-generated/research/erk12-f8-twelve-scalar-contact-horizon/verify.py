"""The genuine horizon equation and its nonidentically-zero alternatives."""
from sympy import Poly, cancel, diff, factor, symbols
s,h,k,u,v=symbols('s h k u v')
A=3*s*s-15*s+20
B=12*s*s-45*s+40
Q=15*(s-2)**2
D=3*s*s*B**2-15*s*B*Q+20*Q**2
f=lambda t:(t-h)*(t-k)
t0=A/Q
t1=(s-2)/s
x0=B/Q
x1=2/s
r=s*x0
omega=r**3*(3*r*r-15*r+20)/16
sig0=-x0*t0
sig1=omega*x1*t1
F=sig0*f(t0)*(u*t0-v)+sig1*f(t1)*(u*t1-v)
N=-8*s*s*A*(A-h*Q)*(A-k*Q)*(u*A-v*Q)+B**2*D*(s-2)*(
        (1-h)*s-2)*((1-k)*s-2)*((u-v)*s-2*u)
assert Poly(N,s).degree()==14
assert cancel(F*(8*Q**5*s**2/B)-N)==0
assert N.subs(s,0)==1843200000*u
Z=N.subs(u,0)
assert Z.subs(s,2)==0 and factor(diff(Z,s).subs(s,2))==-1536*h*k*v
print('undivided true contact equation times 8 Q^5 theta^2 / B gives degree <=14')
print('horizontal nontriviality at theta 0; vertical simple diagnostic root at theta 2')
