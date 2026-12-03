"""Exact u-first third and fourth clean polynomial identities."""
import sympy as s

a, x, k, y=s.symbols("a x k y")
P=lambda X:3*X*X-15*X+20
W0=lambda X:-s.Rational(1,12)*X**3*P(X)
Dis=lambda X:s.Rational(1,3)*X*X*(X-1)*(3*X-7)
W= W0(x)+k*5*a*a*(a-2)**2/4
L=lambda X:-(X-2)*(3*a-8)/P(a)
Sc=lambda X:2+2*(X-2)*(a-2)**2/P(a)
la=lambda X:4*L(X)+Sc(X)+2
m4=(x**5-W)/5
m3=x**4/4
m2=x**3/3
wp=-s.Rational(4,3); wq=W0(a)
Bp=(2*m2-m3-k*a*a*(2-a))/4
res1=m4-s.Rational(10,3)*m3+s.Rational(7,3)*m2-Bp*wp+k*(wq-Dis(a))-L(x)*W
res2=2*m4+4*m3-8*m2-x**6/6+k*a*a*(a-2)**2*(a+2)-Sc(x)*W
B=x**3*(x-a)*(x-2)*(3*a*x-8*a-8*x+20)
d=a*a*(a-2)**2
f=3*a**3-3*a*a-10*a+(40-15*a)*x
g=6*a**3-26*a*a+30*a-5*(a-2)**2*x
assert s.cancel(4*P(a)*res1+B+d*f*k)==0
assert s.cancel(6*P(a)*res2-B-3*d*g*k)==0
assert s.cancel(3*g-f-5*P(a)*(a-x))==0
b=(8*a-20)/(3*a-8)
assert s.cancel((la(y)*W0(y)+y**4*(y*y-6*y+10)/6)
                -5*(3*a-8)*y**3*(y-2)*(y-a)*(y-b)/(6*P(a)))==0
print("u-first: zero clean3 tap; forced clean clock; nonzero clean4 contrast")
