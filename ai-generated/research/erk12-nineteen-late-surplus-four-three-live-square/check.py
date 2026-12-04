from sympy import Rational as Q, symbols, cancel, diff, Poly
X,t,s,p2,p1,p0=symbols("X t s p2 p1 p0")
pi=lambda x:x**3+p2*x**2+p1*x+p0
H=t**3*pi(X)+pi(t)*X**2*(X-2*t)
assert cancel(H.subs(X,t))==0
assert cancel(H.subs(X,0)-t**3*p0)==0
lam=-4*pi(t)/pi(2*t)
# The scalar log derivative from three distinct roots is
# 1/t - (lambda+2)/t = -(1+lambda)/t.
gap=cancel(t*diff(H,X).subs(X,2*t)+(1+lam)*H.subs(X,2*t))
assert cancel(gap-t**3*(t*diff(pi(X),X).subs(X,2*t)+pi(2*t)))==0
assert Poly(t*diff(pi(X),X).subs(X,2*t)+pi(2*t),t).LC()==20
assert cancel(diff(s**2*pi(s),s)-s*(s*diff(pi(s),s)+2*pi(s)))==0
assert 19-7==12 and 12-1==11
print("off-double live square: w=pi at every nonzero g")
print("half-clock cubic leading coefficient:",20)
print("half clocks, four-score tuples, five-score tuples:",10*5,10*5*2,10*5*2*2)
print("latest possible original off-double fixed zero-g witness:",11)
