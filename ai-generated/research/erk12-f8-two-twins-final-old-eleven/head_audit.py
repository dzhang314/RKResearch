"""Exact original s1 first moments and the final-matched quartic ratio identity."""
import sympy as S
Y,a,s,d,D_s,I=S.symbols("Y a s d D_s I")
E0=a*(d+S.Rational(1,2))-S.Rational(1,3)
F0=-a*(d+S.Rational(1,2))/2
E=((1-s)*2*a/3+(s-a)*E0/d)/(1-a)
F=(s-a)*F0/(d*(1-a))
M=S.Matrix([[a-E,1-a],[-a/2-F,d+a/2]])
r=S.Matrix([s**3/3-a*s*s/2,a*s*s/4])
W=M.inv()*r
T=4*a*a*d*s+2*a*a*d+a*a-4*a*d*d*s+4*a*d*d-12*a*d*s+2*a*d-a*s+4*d*s
assert S.cancel(W[0]*T+d*s*s*(a-1)*(-6*a*d+2*a*s-3*a+4*d*s))==0
b=(r[0]-(a-E)*D_s)/(1-a)
assert S.cancel(((-a/2-F)*D_s+(d+a/2)*b-r[1])+
    (D_s*T+d*s*s*(a-1)*(-6*a*d+2*a*s-3*a+4*d*s))/(12*d*(a-1)**2))==0
A=(D_s/s+a/2)/(s-a)
B=-a/2-a*A
K=Y*(Y-1)*(A*Y+B)
assert S.cancel(K.subs(Y,a)+(a-1)*a*a/2)==0
assert S.cancel(K.subs(Y,s)-(s-1)*D_s)==0
assert K.subs(Y,0)==K.subs(Y,1)==0
print("exact original s1 solve, true old contrast interpolant and squared-root-free χ relation")
