"""Exact arithmetic for the small-clock clean-cubic disagreement theorem."""
import sympy as S
x,t,w,h=S.symbols('x t w h')
D=lambda z:132*z**5-330*z**4+300*z**3-120*z**2+20*z-1
for k in [2,4]:
    assert S.gcd(D(x),D(2-2*k*x/5),x)==1
assert S.gcd(D(x),D(4*x/5),x)==1 and S.gcd(D(x),(4*x/5)*(4*x/5-1),x)==1
print('Over QQ neither 2t/5 nor 4t/5 can be the compulsory half clock; 4t/5 cannot be fixed.')
a=(1-S.sqrt(15)/5)*t/2;c=t-a
assert S.simplify((a*a+c*c)/t-4*t/5)==0
g=(x-a)*(x-t/2)*(x-c)
assert S.simplify(S.diff(g,x).subs(x,a)-S.diff(g,x).subs(x,c))==0
assert S.simplify(S.diff(g,x).subs(x,a)/t**2)==S.Rational(3,10)
assert S.simplify(S.diff(g,x).subs(x,t/2)/t**2)==-S.Rational(3,20)
assert S.simplify((a*(a-x)-c*(c-x))-(a-c)*(t-x))==0
assert S.simplify((a*(a-x)+c*(c-x))-t*(4*t/5-x))==0
print('The two possible aligned outer Gaussian roots force e=t or e=4t/5, with the midpoint of opposite derivative sign.')
K=-x**2*(6*x*x-23*x+21)/12
B=x**2*(x-2)**2/4
assert S.Poly(K,x).nth(4)==-S.Rational(1,2) and S.Poly(B,x).nth(4)==S.Rational(1,4)
assert S.expand(S.Rational(4,5)*h*(S.Poly(K,x).nth(4)-(w+7)/4)+(w+9)*h/5)==0
print('At a dirty target sharing e, the two values of the original Y0 differ by (w+4)H/5.')
