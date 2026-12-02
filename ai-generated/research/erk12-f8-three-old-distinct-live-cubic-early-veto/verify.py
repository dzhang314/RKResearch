"""Exact live-cubic original second scalar determinant."""
from sympy import Matrix, Rational, cancel, diff, expand, interpolate, resultant, symbols
u,s,t,h,Y=symbols('u s t h Y')
xi=-2+4/(3*u)
a1=s*s*(3-2*s)/(2*u)
b1=s*s*(s-1)
hs=-a1*u*u/2
h1=-u/4
assert cancel(u*a1+b1-s*s/2)==0
assert cancel(u*u*a1+b1-s**3/3-xi*hs)==0
assert cancel((b1*h1).subs(s,Rational(3,2))+9*u/32)==0
F=-(Y-1)/(2*s-3)
Q=interpolate([(1,1/u-2*u),(s,(a1*u**3+b1-s**4/4)/hs)],Y)
a=-2*h/u**2
b,c=Matrix([[1,s],[1,s*s]]).inv()*Matrix([t*t/2+2*h/u,t**3/3+(xi+2)*h])
G0=b*h1+c*hs-h*F.subs(Y,t)
G1=a*u**3+b+s**3*c-t**4/4-h*Q.subs(Y,t)
C0=-4*(2*s*s-s-3*t)*h+t*t*u*(2*s-3)*(2*s*t-3*s-t)
C1=-4*(4*s*s-3*s*t-5*s+3*t)*h+t*t*u*(2*s-3)*(4*s*t-6*s-3*t*t+4*t)
assert cancel(G0*12*(2*s-3)-C0)==0
assert cancel(G1*12*u*(2*s-3)-C1)==0
R=-36*t*t*u*(s-t)**2*(2*s-3)*(t-1)
assert expand(resultant(C0,C1,h)-R)==0
assert expand(diff(C0,h)*C1.subs(h,0)-diff(C1,h)*C0.subs(h,0)-R)==0
print('literal first scalar and zero-H guard; two original second-scalar affine residuals')
print('undivided numerator determinant -36 t^2 u (s-t)^2 (2s-3)(t-1)')
