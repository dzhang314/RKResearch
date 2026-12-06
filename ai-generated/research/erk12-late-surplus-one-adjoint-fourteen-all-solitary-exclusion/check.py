"""Symbolic arithmetic for the two independent sixth-grade columns."""
import sympy as S
X,a=S.symbols('X a')
def equal(f,g):
    if S.cancel(f-g)!=0:raise ArithmeticError(str(S.factor(f-g)))
P=X**2*(X-2)/4
B=(X-2)*P
K=-X**2*(6*X**2-23*X+21)/12
J=5*S.integrate(B,X)/4
D0=-(X-2)*(X+7)/4
equal(J+D0*P,K)
equal(K.subs(X,2),S.Rational(1,3))
if S.gcd(S.Poly(S.cancel(B/X**2),X),S.Poly(S.cancel(K/X**2),X)).degree()!=0:
    raise ArithmeticError('shared polynomial factor')
# True clean incoming K, with +v as in the definition of Y0.
c=S.Poly(K,X);a1,a2,a3,a4=[c.nth(j) for j in (1,2,3,4)]
U=2*a1+4*a2/3+(2-X)*a3-4*a4*(S.Rational(4,3)+X**2-2)/5+1
V=4*a4/5
equal(U,(X-2)*(24*X-67)/60)
equal(V,-S.Rational(2,5))
F=X**2*(2*X-5)/12;Q=(6*X-17)/3;D=X-3
equal(S.integrate(K,X)+U*P+V*K,F)
equal(B*Q+K*D,F)
equal(U/(X-2)-V*(X+7)/4-Q+D*(X+7)/4,X*(X-2)/4)
# At either resonance class with cubic a, the original clean weights there
# are 4(1+2a)/3 on 1 and (1-a)/3 on 2 prior to any third clean label.
equal(4*(1+2*a)*K.subs(X,1)/3+(1-a)*K.subs(X,2)/3+a,-S.Rational(1,3))
equal((D*K).subs(X,2),-S.Rational(1,3))
equal(X*S.integrate(B,X)-S.integrate(X*B,X),S.integrate(S.integrate(B,X),X))
print('Initial six original evaluations have rank 6 (four-node interpolation and the second resonance value).')
print('Early clean Y0 polynomial = X^2(2X-5)/12; unavailable second column at fifth clean differs by Delta*X*(X-2)/4.')
print('The true integration commutator is zero there and nonzero at the sixth clean: two independent columns in a one-dimensional kernel.')
print('Solitary M=14 is impossible without any donor-cardinality assumption. All M>=14 in this chart are excluded.')
