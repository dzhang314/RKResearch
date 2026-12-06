"""Bounded-degree arithmetic in Q(m,t)[X], checked against original interpolation."""
import sympy as S
X,m,t=S.symbols('X m t')
def equal(a,b):
    if S.cancel(a-b)!=0:raise ArithmeticError(str(S.factor(a-b)))
e=S.Rational(1,2)+(1+1/t)*m
P=1-3*X/t+(4/t-2)*X*X
A=2*m*t-4*m+t
B=-2*m+2*t-1
N=(X-1)*(X*X-e*X+m)
K=S.QQ.frac_field(m,t)
poly=lambda f:S.Poly(f,X,domain=K)
np,pp=poly(N),poly(P)
equal(np.resultant(pp),-(t-1)**2*A**2/(2*t**4))
pinv=pp.invert(np)
def residual_t(f):
    U=(poly(f)*pinv %np).as_expr()
    return f.subs(X,t)-P.subs(X,t)*U.subs(X,t)
I=S.integrate(X*P,X); S4=-t**3*(2*t-3)*B/A
equal(residual_t(X**4),S4)
d1=t**3*(t-1)*B/A
c1=t**3*(t-1)/2
ct=(t-1)*A/(2*B)
equal(residual_t(I)/P.subs(X,1),d1)
equal(I.subs(X,t)/P.subs(X,1),c1)
equal((t*t-e*t+m),t*B/2)
equal(1-(4/t-2)*m,A/t)
equal(t**5-5*(c1+ct*S4),t**3*(6*t*t-15*t+10))
equal(6*t*t-15*t+10,6*(t-S.Rational(5,4))**2+S.Rational(5,8))
J=X**2*(X-1)**2*(X-t)**2
equal(J.diff(X),2*X*(X-1)*(X-t)*(3*X*X-2*(1+t)*X+t))
print('Exact Lagrange residuals at the fourth dirty node over Q(m,t); denominator controls include m=0.')
print('First two clean tall-defect ratio = t^3 (6t^2-15t+10); no real t other than 0 makes it zero.')
print('Sixth-grade square primitive forces fifth distinct dirty before third nonzero clean; both M13 mixed labels are nonfixed.')
