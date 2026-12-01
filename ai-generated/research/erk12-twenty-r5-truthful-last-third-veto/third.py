"""Exact necessary original third-scalar determinant and collision factors."""
import sympy as s
F=s.Rational
l,t,z=s.symbols('ell t z')
C=l*l-4*l+1
T=-l*(l+1)/C
pol=lambda x:x*x*(x-1)**2
gam=(t-l)*pol(t)/pol(l)
om=(pol(t)-gam*s.diff(pol(l),l))/pol(l)
q=s.factor(om*(1-l)/(1-t))
be=l*l*(t-l)/(1-t)
I=lambda x:s.Matrix([[F(1,k+1)*x**(k+1)for k in range(1,5)]])
E=lambda x:s.Matrix([[x**k for k in range(1,5)]])
Ol=E(l)-be*E(1)
Ot=E(t)-be*q*E(1)
Uz=(1-z)/(1-l)*I(l)+be*(z-l)/(1-l)*I(1)
D=s.factor(s.Matrix.vstack(Ol,Ot,I(z),Uz).det())
expected=-l**6*z**2*(z-l)*(l-2)*(l-1)**3*(l+1)*(z-1)*(C*z+l*l+l)**2/(10*(2*l-1)*C**4)
assert s.factor(D.subs(t,T)-expected)==0
span=s.Matrix([[l*(l-1),l*l*(l-1)],[t*(t-1),t*t*(t-1)]])
assert s.factor(span.det()-l*t*(l-1)*(t-1)*(t-l))==0
assert (T.subs(l,2),T.subs(l,-1),T.subs(l,F(1,2)))==(2,0,1)
print('two true original donor observation rows are independent on B4')
print('exact full four-input third determinant factors into clock collisions at 0, 1, ell, t')
print('both extra exterior ell factors already violate the actual second clock guards')
