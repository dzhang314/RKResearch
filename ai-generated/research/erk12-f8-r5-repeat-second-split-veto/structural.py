"""Exact polynomial exclusion of a differing immediate third receiver."""
import sympy as S
p,s,Y=S.symbols('p s Y')
B=Y*(Y-1)*(Y-S.Rational(2,3))
F=Y*(Y-1)*(Y-S.Rational(1,2))
q=S.diff(Y**2*(Y-p)*(Y-1)**2/5,Y)
I=lambda f,z:S.integrate(f,(Y,0,z))
a=S.cancel(I(F,p)/((p-1)*I(B,p)))
D=S.Matrix([[B.subs(Y,p),B.subs(Y,s),-1],
 [F.subs(Y,p),F.subs(Y,s),-a*(s-1)],[q.subs(Y,p),q.subs(Y,s),0]]).det()
R=90*p**3*s-45*p**3-90*p**2*s**2-107*p**2*s+79*p**2+150*p*s*s-14*p*s-36*p-60*s*s+36*s
assert S.factor(D-p*s*(p-1)*(p-s)*(s-1)*R/(10*(9*p*p-20*p+12)))==0
H=-36*p+24*s+79*p*p-23*p*s-24*s*s-45*p**3-44*p*p*s+60*p*s*s+45*p**3*s-36*p*p*s*s
G=225*p**4-705*p**3+789*p**2-372*p+64
assert S.factor(S.resultant(R,H,s)+54*p*(p-1)**3*(3*p-2)*(45*p*p-79*p+36)*G)==0
assert S.Poly(G,p).count_roots(-S.oo,S.oo)==0
assert S.discriminant(45*p*p-79*p+36,p)==-239
assert S.discriminant(9*p*p-20*p+12,p)==-32
assert S.gcd(H.subs(p,S.Rational(2,3)),R.subs(p,S.Rational(2,3)))==1
print('Exact real immediate-twin pivot: quartic real-root count 0; exceptional 2/3 linear gcd 1.')
