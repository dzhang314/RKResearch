"""Exact origin-slot identities, including the extra real fourth-row minor."""
import sympy as s
F=s.Rational
Y,l,t,z,u=s.symbols('Y ell t z ratio')
I=lambda x:s.Matrix([[F(1,j+1)*x**(j+1)for j in range(1,5)]])
E=lambda x:s.Matrix([[x**j for j in range(1,5)]])
ip=lambda f,x:s.integrate(f,(Y,0,x))
f=Y*(Y-l);g=Y*f
assert s.factor(ip(f,z)*ip(g,l)-ip(g,z)*ip(f,l)-l**3*z*z*(z-l)**2/24)==0
print('active zero second: original next-row donor-null primitive determinant is live')
V0=(t*I(1)-I(t)/u)/(t-1);Ut=E(t)-u*E(1)
assert all(s.factor(V0[0,j]+t*Ut[0,j]/(u*(t-1)*(j+2)))==0 for j in range(4))
print('active zero third: every original coordinate ratio is proportional to distinct 1/(j+1)')
C=t*t-4*t+1
Z=-t*(t+1)/C
U=t**3*(2-t)/(2*t-1)
q=t**3*(t-2)*(t+1)**2*(5*t*t-14*t+5)/C**4
M=s.Matrix.vstack(E(t)-U*E(1),E(Z)-q*E(1),(t*I(1)-I(t)/U)/(t-1))
D=M[:,:3].det()
assert s.factor(D-t**4*(t-1)**3*(t+1)**2*(t*t-t+1)/(4*C**4))==0
print('active zero fourth: exact live 3×3 evaluation/primitive minor, no division by S_z')
