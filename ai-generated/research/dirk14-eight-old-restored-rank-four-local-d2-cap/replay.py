"""Exact algebra used in the restored grade-eight rank-four proof."""
from sympy import symbols,Rational as Q,integrate,expand,cancel,Poly
x,t,y,a,b,h,d=symbols("x t y a b h d")
B=(x-1)*(x-a)*(x-b)
F=B**2
sigma=-F.diff(x)
tau=-(x*F).diff(x)
Jf=lambda p:integrate(p.subs(x,t),(t,x,1))
assert expand(tau-x*sigma+F)==0
assert all(expand(v.subs(x,u))==0 for v in (sigma,tau)for u in (1,a,b))
assert expand(Jf(sigma)-F)==expand(Jf(tau)-x*F)==0
assert expand(d*tau-x*F-x*(d*sigma-F)+d*F)==0
assert Poly(sigma,x).degree()==5 and Poly(tau,x).degree()==6
print("Two exact primitive-contact generators; their simultaneous restoration fails at the first physical noncopy.")

J=lambda f,z:integrate(f,(t,0,z))
C=t*(t-1)
j=[J(t**i*C,y)for i in range(3)]
k=[1/(6*h),1/(12*h),1/(20*h)]
delta=(j[2]-y*j[1])*(k[1]-y*k[0])-(k[2]-y*k[1])*(j[1]-y*j[0])
assert cancel(delta-y**3*(y-1)**3/(120*h))==0
C=t*(t-1)*(t*t-t+Q(1,5))
assert J(C,1)==J(t*C,1)==0
assert expand(J((t-y)*C,y)+y**3*(y-1)**3/30)==0
print("The constant-cost P4 and pure P5 Lobatto second contacts have only collision roots.")
