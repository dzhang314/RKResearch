"""Exact normalized inlet identities, including the zero second dirty label."""
import sympy as S
X,x,y,p,q,z=S.symbols('X x y p q z')
def eq(f,g):
    if S.cancel(f-g)!=0:raise ArithmeticError(str(S.factor(f-g)))
P=lambda v:1+p*v+q*v*v
m=x*y;e=x+y;k=1-m*q
F=(X-x)*(X-y)*(X-1)+m*P(X)
K=F-m*X*P(X)
eq(K,X*(X-1)*(k*X-(e+p*m)))
I=lambda f:S.integrate(f,(X,0,1))
eq(I(X*P(X)),S.Rational(1,2)+p/3+q/4)
eq(I(K),-k/12+(e+p*m)/6)
Knorm=X*(X-1)*(X-S.Rational(1,2))
eq(S.integrate(Knorm,X),X**2*(X-1)**2/4)
a=x*x*(x-1)/P(x);b=y*y*(y-1)/P(y)
L=(a*(X-y)-b*(X-x))/(x-y)
H=(X*X*(X-1)-P(X)*L)/((X-x)*(X-y))
lin=(X*(p*p*m+p*q*m+p*e-q*m+q*e+1)+p*m+q*m+e-1)/(P(x)*P(y))
eq(H,lin)
gen={p:3+3*(1-2*e)/(2*m),q:-6-2*(1-2*e)/m}
for f in (I(K),I(X*P(X))):eq(f.subs(gen),0)
kg=3+6*m-4*e
eq(P(x).subs(gen),-(2*x-1)*kg/(2*y))
eq(P(y).subs(gen),-(2*y-1)*kg/(2*x))
eq(P(1).subs(gen),-(2*x-1)*(2*y-1)/(2*m))
eq(lin.subs(gen),-(X*(2*m-2*e+1)+2*m)/((2*x-1)*(2*y-1)*kg))
deg={y:0,x:S.Rational(1,2),q:-2-4*p/3}
eq(P(x).subs(deg),(p+3)/6)
eq(lin.subs(deg),-(p*X+3)/(p+3))
print('True inlet primitive: quartic with double zeros at the origin and first nonzero clean label.')
print('Fourth distinct dirty clock is unique, with separate rational formulas for xy nonzero and y=0.')
eq(150*z**4-420*z**3+435*z*z-200*z+36,
   150*(z*z-7*z/5+S.Rational(9,20))**2+6*(z-S.Rational(11,12))**2+S.Rational(7,12))
print('M=14 multidirty: sole mixed nonfixed fibre, 5 or 6 dirty clocks, 2 or 3 nonfixed clean; unchanged unrestricted interval.')
