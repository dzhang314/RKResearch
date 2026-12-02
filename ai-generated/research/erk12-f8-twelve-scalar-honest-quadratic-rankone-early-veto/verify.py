"""Original third-real-scalar rows with honest scalar quadratics."""
from sympy import Matrix, cancel, diff, expand, interpolate, resultant, symbols
s,u,t,h,Y=symbols('s u t h Y')
g1=-s*s/4
g2=u*u*(2*u-3*s)/(4*s)
xi=-2+4*s/3
alpha=-2*h
b,d=Matrix([[s,u],[s*s,u*u]]).inv()*Matrix([t*t/2+2*h,t**3/3+(xi+2)*h])
L1=-s*(Y-s)/(2*u-3*s)
F1=interpolate([(s,s*s-2),(u,(-2*g2+u*u*s*(u-s)-u**4/4)/g2)],Y)
E0=b*g1+d*g2-h*L1.subs(Y,t)
E1=alpha+b*s**3+d*u**3-t**4/4-h*F1.subs(Y,t)
C0=-4*s*(3*s*t+s*u-2*u*u)*h-t*t*(3*s-2*u)*(s*t+3*s*u-2*t*u)
C1=4*s*(3*s*t-5*s*u-3*t*u+4*u*u)*h+t*t*(3*s-2*u)*(4*s*t-6*s*u-3*t*t+4*t*u)
assert cancel(E0*12*s*(3*s-2*u)-C0)==0
assert cancel(E1*12*(3*s-2*u)-C1)==0
R=-36*s*s*t*t*(s-t)*(3*s-2*u)*(t-u)**2
assert expand(resultant(C0,C1,h)-R)==0
assert expand(diff(C0,h)*C1.subs(h,0)-diff(C1,h)*C0.subs(h,0)-R)==0
assert cancel((u**2*(u-s)/s**2)*g1+u**2*(u-s)/4)==0
assert expand((-u**2*(u-s)/4).subs(u,3*s/2)+9*s**3/32)==0
print('actual third-scalar quartic rows give the two guarded affine numerators')
print('undivided numerator resultant -36 s^2 t^2 (s-t)(3s-2u)(t-u)^2')
print('actual zero second cubic gives a live quartic at u=3s/2 before any division')
