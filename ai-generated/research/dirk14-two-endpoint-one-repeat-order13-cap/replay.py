"""Independent exact replay of both zero-pooled repeat tail factors."""
from sympy import symbols,integrate,factor,cancel
T,a,y,z=symbols('T a y z')
def I(p,v):return integrate(p,(T,0,v))
# Both weighted taps of a repeated zero mass combine via the actual difference.
w,h,n,p=symbols("w h n p")
assert cancel(h*n-h*p-(h/w)*(w*n-w*p))==0
# Pure endpoint source; degree 3 on 0,z,y gives z=2y.
assert cancel(I(T*(T-z)*(T-y),z)-z**3*(2*y-z)/12)==0
mz=I(T*(T-z),z)/(y*(y-z))
ma=I(T*(T-a)*(T-z),a)/(y*(y-a)*(y-z))
Dz=-I(T*T*(T-z)*(T-y),z)
Da=-I(T*(T-a)*(T-y)*(T-z),a)
assert cancel((Da*mz-Dz*ma).subs(z,2*y)-a**3*y*(2*y-a)**3/(15*(y-a)))==0
print("Exact local-D2 ghost cross factor: a^3*y*(2*y-a)^3/(15*(y-a)).")
# Nonlocal D2: actual z column on 0,z,y,1 fixes the normalized proper axis.
m1=I(T*(T-y)*(T-z),z)/((1-y)*(1-z))
my=I(T*(T-1)*(T-z),z)/(y*(y-1)*(y-z))
rho=-m1/(6*my)
assert cancel(my-z**3*(2-z)/(12*y*(y-1)*(y-z)))==0
assert cancel(m1-z**3*(2*y-z)/(12*(1-y)*(1-z)))==0
rr=y*(y-z)*(2*y-z)/(6*(1-z)*(2-z))
assert cancel(rho-rr)==0
D4z=-I(T*(T-1)*(T-y)*(T-z),z)
F=D4z/m1
P=T*(T-a)*(T-y)*(T-z)
J=I(T*(T-a)*(T-z),a)
L=(1-z)*(1-a)-y*(y-z)*(y-a)/(6*rr)
C=((1-a)*(1-y)*(1-z)-F)*J-I(P,a)*L
assert cancel(C+a**3*(z-a)**3*(y-1)*(z-1)/(10*(2*y-z)))==0
print("Exact nonlocal-D2 axis rho and cleared terminal factor -a^3*(z-a)^3*(y-1)*(z-1)/(10*(2*y-z)).")
