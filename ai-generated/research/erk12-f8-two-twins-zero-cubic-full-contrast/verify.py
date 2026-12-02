"""Arithmetic checks for the zero-cubic four-clock moment obstruction."""
import sympy as S
from math import prod
Y,s,u,t=S.symbols("Y s u t")
P=Y*(Y-1)*(Y-s)
I=S.integrate(P,Y)
tap=lambda y:(S.sympify(y)**2/2-S.sympify(y)**3/3)/(s*(1-s))
assert S.cancel(I.subs(Y,1)*tap(s)-I.subs(Y,s)*tap(1)-s*(s-1)/24)==0
print("actual s-clock aggregate and pure forward primitive determinant s(s-1)/24")
A=(Y-t)*I
assert S.expand((Y-t)*S.diff(A,Y)-A-(Y-t)**2*P)==0
assert S.degree(A,Y)==5 and S.rem(A,Y*Y,Y)==0
T=(S.Integer(1),s,u,t)
E=S.prod(Y-x for x in T)
def evalsum(A,wt):
    return S.cancel(sum(w*A.subs(Y,x)/S.diff(E,Y).subs(Y,x)for x,w in zip(T,wt)))
a,b,c,d=S.symbols("a b c d")
assert S.cancel(evalsum((Y-t)**2*P,(a,b,c,d))-c*u*(u-t))==0
print("exact degree-five original moment/product identity isolates live gamma_u u(u-t)")
# Independent fixed basis input: 4 nonzero live nodes, arbitrary signed coeffs.
N=(S.Integer(1),S.Rational(2,5),-S.Rational(7,8),S.Rational(19,7))
M=S.Matrix([[x**j for x in N]for j in range(2,6)])
assert M.det()==prod(N)**2*prod(y-x for i,x in enumerate(N)for y in N[i+1:])
assert M.det()!=0
print("moment multiplier cannot be zero: actual four-site Vandermonde")
