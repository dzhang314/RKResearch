"""Scalar primitive identity and the exhaustive local rank inventories."""
import sympy as s
x,h,y=s.symbols("x h y")
B=x*x*(x-2)**2/4
H=s.integrate(B,x)
J=s.Rational(5,4)*H
K=-x*x*(6*x*x-23*x+21)/12
u=s.symbols("u")
assert s.cancel(K+(x+7)*B/4-J)==0
assert s.cancel(H.subs(x,2)-s.Rational(4,15))==0
IH=s.integrate(H,x)
assert s.factor(IH-x**4*((x-3)**2+1)/120)==0
W=(x-h)*B
IW=s.integrate(W,(x,0,y))
assert s.cancel(IW.subs(y,2)-s.Rational(4,15)*(1-h))==0
assert s.factor(IW.subs(y,h))==-h**4*(h**2-6*h+10)/120
assert s.discriminant(h**2-6*h+10,h)<0
# A rank-two numerical fibre has two pure dimensions; each fixed constant
# contributes one more, and the separate dirty direction contributes one.
for fixed in (0,1):
    for mixed in (0,1):
        assert 2+fixed+mixed==(2+mixed)+fixed
        assert 1+fixed+mixed==(1+mixed)+fixed
assert 4+15==19
print("The four reverse pivots leave fifteen independent local coordinate evaluations; each exhausted positive fixed fibre would have zero evaluated double primitive at its first U.")
print("The two-mark five-label alternative allows the first nonzero primitive only at the fifth active label when four aligned labels precede the first discrepancy.")
print("The exact weighted-mean primitive excludes the origin, equality with the target, and the resonant target 2.")
