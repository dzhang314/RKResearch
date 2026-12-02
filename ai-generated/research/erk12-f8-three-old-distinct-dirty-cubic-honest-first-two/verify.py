"""Cubic-honest first/second scalar gate with both dirty old responses."""
from sympy import Matrix, cancel, expand, factor, symbols
u,z,s,t,U=symbols('u z s t U')
r=u*u/(2*z)
A=u+r;B=u*u+r
assert cancel(3*B/(2*A)-3*u*(2*z+1)/(2*(u+2*z)))==0
d=-u*u/2
assert factor(Matrix([[d,u*d],[z,z]]).det()+u*u*z*(1-u)/2)==0
a,c=Matrix([[U,s],[2*s*U/3,s*s]]).inv()*Matrix([t*t/2,t**3/3])
assert cancel(a*U-t*t*(3*s-2*t)/(2*s))==0
assert cancel(c-t*t*(t-s)/s**2)==0
err=a*U*s*s/2+c*s**3-t**4/4
assert factor(err+t*t*(t-s)**2/4)==0
print('independent d,Yd old markers; actual first honest s and live blend guards')
print('literal second-scalar rank-one quartic residual -t^2(t-s)^2/4')
