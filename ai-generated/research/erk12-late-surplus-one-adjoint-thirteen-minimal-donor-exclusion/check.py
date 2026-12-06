"""Universal exact polynomial identities for the six-label rank obstruction, over QQ."""
import sympy as S
z,w,l,v,q,delta,lam=S.symbols('z w l v q delta lambda')
B=z**2*(z-2)**2/4
K=-z**2*(6*z**2-23*z+21)/12
J=5*S.integrate(B,z)/4
IK=S.integrate(K,z);IzB=S.integrate(z*B,z)
def eq(x,y):assert S.cancel(x-y)==0
eq(J,K+(z+7)*B/4)
eq(S.integrate(J,z),z**4*((z-3)**2+1)/96)
# Original clean scalar incoming moments, the quartic derived on this chart.
m2=z**3/3+4*v/3;m3=z**4/4+(2-z)*v
m4=z**5/5+S.Rational(4,5)*(q-(z**2-S.Rational(2,3))*v)
Lu=q+(2*z-S.Rational(10,3))*v
eq(S.Rational(5,4)*(Lu-m4/4+m3-m2),q+(z+7)*(z-2)*v/4-J)
d=z-S.Rational(13,5);r=-z*(z-2)/4
eq(IK,d*J+r*B)
eq(2*IK+3*IzB,(2*z-S.Rational(14,5))*J)
# Last-row correction to the rank obstruction after the first mismatch.
eps=S.Rational(5,4)*lam*delta
eq(2*(-(w+7)*lam*delta/4)+3*w*lam*delta-(2*l-S.Rational(14,5))*eps,2*(w-l)*eps)
# The five aligned inputs after division by z^2 are a basis of QQ[z]_{<=4}.
cols=[S.Poly(S.cancel(p/z**2),z)for p in (B,z*B,z**2*B,K,z*K)]
mat=S.Matrix([[f.nth(i)for f in cols] for i in range(5)])
assert mat.det()!=0
print('Original clean moment-to-defect identity, both corrected-primitive identities, and last-row difference verified over QQ.')
print('Aligned degree-four coefficient determinant:', mat.det())
print('Integral of J: z^4*((z-3)^2+1)/96, strictly positive for real z != 0.')
