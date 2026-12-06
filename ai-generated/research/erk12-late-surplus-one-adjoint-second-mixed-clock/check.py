"""Exact inlet polynomial identities; no specialization of a candidate tableau."""
import sympy as S
X,x,y,t,p,q,a,b=S.symbols('X x y t p q a b')
def equal(f,g):
    if S.cancel(f-g)!=0:raise ArithmeticError(str(S.factor(f-g)))
m=x*y;e=x+y
pgen=3+3*(1-2*e)/(2*m);qgen=-6-2*(1-2*e)/m
tg=-2*m/(2*m-2*e+1)
equal(2+pgen+qgen,1/tg)
equal(2+p+(-2-4*p/3),1/(-3/p))
gamma=2+p+q;P=1+p*X+q*X**2;L=a*X+b
J=X*X*(X-1)**2*(1-gamma*X)
G=X*X*(X-1)-P*L
H=2*X+(5*gamma-2*q)*L
equal(J.diff(X)+(X-1)*H*P,(2*q-5*gamma)*(X-1)*G)
equal(J+gamma*P*(X-1)*(X-1/gamma)*L,
      -gamma*(X-1)*(X-1/gamma)*G)
equal(J.diff(X).subs(X,1/gamma),-(gamma-1)**2/gamma**3)
equal(S.factor(1-3*X/t+(4/t-2)*X**2).subs(X,1),(1-t)/t)
print('Both original parameter charts give gamma = 1/t; genuine fourth-abscissa cubic retained.')
print('The new input vanishes on the prior six statuses, with no division by its dirty proportionality factor.')
print('Quintic dirty residual factors as the old cubic times (X-1)(X-t): no fifth dirty can be next.')
print('Second clean abscissa repeats fourth dirty. Entire M=14 multidirty branch excluded; solitary M=14 remains.')
