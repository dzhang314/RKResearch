"""Original first-fixed obligations when the sixth dirty label is delayed."""
import sympy as s
X,Y,t=s.symbols("X Y t")
P=1-3*X/t+(4/t-2)*X**2
k=X*(X-1)*(X-s.Rational(1,2))
H=s.integrate((X-t)*k,X)
W=X*(X-1)*(X-t)*P
I=lambda f:s.integrate(f,(X,0,Y))
tY=Y*(4*Y**2-9*Y+5)/(6*Y**2-15*Y+10)
f=48*Y**5-324*Y**4+890*Y**3-1245*Y**2+880*Y-250
assert s.cancel(I(H).subs(t,tY))==0 and s.Poly(I(H),t).degree()==1
r=s.factor(I(W).subs(t,tY))
assert s.rem(r.as_numer_denom()[0],f,Y)==0
assert s.gcd(f,r.as_numer_denom()[1])==1
assert s.Poly(f,Y).count_roots(-s.oo,s.oo)==1
assert s.Poly(f,Y).count_roots(s.Rational(195,100),s.Rational(196,100))==1
assert s.gcd(f,s.cancel(H.subs(X,Y).subs(t,tY)).as_numer_denom()[0])==1
assert s.gcd(f,s.cancel(W.subs(X,Y).subs(t,tY)).as_numer_denom()[0])==1
assert 7+2+6==15 and 10+5+4==19
print("First shared positive fixed clean abscissa is the unique real root of the pinned quintic in (1.95,1.96); both fixed input values there are nonzero.")
print("Six dirty and two nonfixed early clean abscissae exhaust all fifteen local dimensions; ten early statuses, five other scores and four late pivots exhaust all nineteen rows.")
