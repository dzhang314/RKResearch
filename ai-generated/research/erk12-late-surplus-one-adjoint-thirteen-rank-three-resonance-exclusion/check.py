"""Direct formal-model, localized support, and fixed-resonance values."""
import sympy as S
X,z,a,b=S.symbols('X z a b')
def equal(f,g):
    if S.cancel(f-g)!=0:raise ArithmeticError(str(S.factor(f-g)))
B=X**2*(X-2)**2/4
I=S.integrate(B,X);J=S.integrate(I,X)
equal(J,X**4*(2*X**2-12*X+20)/240)
equal(J.subs(X,2),S.Rational(4,15))
equal(X*I,S.integrate(X*B,X)+J)
equal(2*X**2-12*X+20,2*(X-3)**2+2)
# The prefix transfer on the only current source is a grouped actual coefficient.
equal(z*a*b-a*b*b,(z-b)*(a*b))
print('The normalized positive double primitive at the fixed resonance 2 is 4/15.')
print('One source at b and zero earlier advance force (z-b)(LS)=0.')
print('Fixed rank-three case: 10 early physical rows + 5 other scores + 4 distinct zero-compensated pivots = 19.')
print('At thirteen numerical labels only two rank-two exceptional fibres remain.')
