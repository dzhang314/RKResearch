"""Exact two-repeat old-fold tail algebra, no sampling."""
from sympy import symbols,integrate,expand,cancel,factor
T,a,b,y,z=symbols("T a b y z")
def j(P,t):return integrate(P,(T,0,t))
C=a**2-2*a*(y+z)+6*y*z
assert expand(j((T-a)*(T-y)*(T-z),a)+a*a*C/12)==0
assert cancel(j((T-z),z)/(y-z)+z*z/(2*(y-z)))==0
assert expand(j((T-y)*(T-z)**2,y)+y*y*(y*y-4*y*z+6*z*z)/12)==0
C2=y**2-2*y*(a+z)+6*a*z
assert expand(C-C2-(a-y)*(a+y-8*z))==0
assert expand(C.subs(z,(a+y)/8)-3*(a-y)**2/4)==0
E=lambda c:b*b-2*b*(a+c)+6*a*c
mya=j((T-a)*(T-z),a)/((y-a)*(y-z))
mza=j((T-a)*(T-y),a)/((z-a)*(z-y))
myb=j((T-b)*(T-a)*(T-z),b)/((y-b)*(y-a)*(y-z))
mzb=j((T-b)*(T-a)*(T-y),b)/((z-b)*(z-a)*(z-y))
assert cancel(mya-a*a*(3*z-a)/(6*(y-a)*(y-z)))==0
assert cancel(mza-a*a*(3*y-a)/(6*(z-a)*(z-y)))==0
assert cancel(myb+b*b*E(z)/(12*(y-b)*(y-a)*(y-z)))==0
assert cancel(mzb+b*b*E(y)/(12*(z-b)*(z-a)*(z-y)))==0
Q=(3*y-a)*(z-b)*E(z)-(3*z-a)*(y-b)*E(y)
assert expand(Q-(y-z)*(3*(a-b)**3+(b-3*a)*C))==0
sc=-a*a*b*b/(72*(y-a)*(z-a)*(y-z)*(z-y)*(y-b)*(z-b))
assert cancel(myb*mza-mzb*mya-sc*Q)==0
print("Exact combined two/three-site supports and all four normalized cardinal taps checked.")
print("Exact full cross numerator (y-z)[3(a-b)^3+(b-3a)A], with A=a^2-2a(y+z)+6yz.")
