import sympy as s
X, a, S, y, e, t = s.symbols("X a S y e t")
P = lambda u: 3*u**2-15*u+20
# One genuinely free dirty-hull calculation: neither z nor r has been set to e.
G = -3*(X-1)/(4*(2*S-5))
g0, g1 = G.subs(X,-2), s.diff(G,X)
D1 = 3*(-5*X*S+20*X+S**2+3*S-30)/(20*(S-5)*(2*S-5))
Sc = 2+2*(S-4)*(X-2)/(3*(S-5))
ell = 4+2*(S-10)*(X-2)/(3*(S-5))
numer = 3*S**2-5*S*X-11*S+20*X-10
assert s.cancel(D1-4*g0/5-g1*(Sc+s.Rational(2,5))-numer/(20*(S-5)*(2*S-5))) == 0
elim = s.resultant(numer, S*X+4*S-10*X-10,X)
assert s.expand(elim + 3*(S-5)*(S**2-2*S-20)) == 0
b=(8*a-20)/(3*a-8)
quartic=3*a**4-6*a**3-84*a*a+360*a-400
assert s.cancel(((a+b)**2-2*(a+b)-20)*(3*a-8)**2-3*quartic) == 0
assert s.cancel(ell.subs({S:a+b,X:2*a*(5-2*a)/(a*a-10*a+20)}))==0
W0=-X**3*P(X)/12; D0=X**2*(X-1)*(3*X-7)/3
v=X**2*(2-X)
assert s.factor(D0-W0+(3*X**2+3*X-14)*v/12)==0
quad=3*y*y-6*y-2; D=6*y**5-57*y**4+131*y**3+210*y*y-920*y+600
sg=(8*y*y-10*y-20)*s.invert(y*y+y-8,quad,y)
R4=((3*y**3+9*y*y-32*y-10)*X**4+(-54*y**3+18*y*y+216*y+60)*X**3
      +(285*y**3-420*y*y-490*y-100)*X**2+(-600*y**3+1200*y*y+400*y)*X
      +440*y**3-1000*y*y)
assert s.rem(sg-2,quad,y)==0 and s.gcd(D,quad)==1
assert s.rem(R4-80*(2*y-3)/3,quad,y)==0
assert s.rem(3*P(y)*R4+8*D,quad,y)==0
d5=lambda u:132*u**5-330*u**4+300*u**3-120*u*u+20*u-1
m=s.div(2*d5(t*X)-X*d5(2*t),X-2,X)[0]
assert s.rem(2*d5(t*X)-X*d5(2*t),X-2,X)==0
r=s.Poly(s.rem(m,X**2-2*X-s.Rational(4,3),X),X).all_coeffs()
assert [s.degree(p,t) for p in r]==[5,5] and s.gcd(*r)==1
print("Independent tenth peer: the dirty-hull-free linear eliminant gives the original quartic.")
print("Fourth dirty / clean contrast at stage ten supplies the next independent input.")
print("Quadratic clock branch: physical relay slope -2/3, constant quartic, gcd 1 at a potential origin pair.")
