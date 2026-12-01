"""Exact nonvanishing scalar moments for the generic old rank/endpoint dispatch."""
import sympy as S
Y,l,t,r=S.symbols("Y l t r")
I=lambda p,x:S.integrate(p,(Y,0,x))
P=Y*(Y-1)
Q=P*P
assert I(S.diff(Q,Y),1)==0
assert S.expand(I(S.diff(Q,Y),l)-l*l*(l-1)**2)==0
def det(h,k,a,b):return S.factor(I(h,a)*I(k,b)-I(k,a)*I(h,b))
j=Y*Y*(Y-l)
assert S.factor(det(j,Y*j,t,l)-l**4*t**3*(l-t)**2/60)==0
j=Y*(Y-r)*(Y-l)
assert S.factor(det(j,Y*j,t,l).subs(r,l)+l**4*t*t*(t-l)**3/60)==0
j=Y*(Y-r)
assert S.factor(det(j,Y*j,r,l)+l*l*r**3*(l-r)**2/24)==0
print("True first-two integral guards and independent old I_l,I_1 / I_l,I_r covectors")

G=Y**5-S.Rational(5,2)*Y**4+S.Rational(25,11)*Y**3-S.Rational(10,11)*Y**2+S.Rational(5,33)*Y-S.Rational(1,132)
assert S.expand(G.subs(Y,1-Y)+G)==0
assert G.subs(Y,1)==S.Rational(1,132)
assert all(I(P*G*Y**i,1)==0 for i in range(5))
print("Exact real endpoint carrier sign and degree-five Jacobi orthogonality")
