#!/usr/bin/env python3
"""Exact universal integral, divisor, and co-site identities."""
from sympy import Matrix, Poly, QQ, Rational as Q, factor, symbols

t,s=symbols("t sigma")
K=QQ.frac_field(s)
p=lambda a:Poly(a,t,domain=K)
T=p(t)
one=p(1)
I=lambda f:f.integrate().eval(1)
A=p(t**3-s*t**2+Q(6,5)*(s-1)*t-(3*s-4)/10)
C4=T*A
C=(T-one)*C4
assert I(C4)==I(T*C4)==I(C)==0
assert A.eval(0)==(4-3*s)/10 and A.eval(1)==(2-s)/10
assert A.degree()==3 and A.LC()==1

# Reconstruct the unique normalized f-height polynomial using true quiet moments.
P=p(t*(t-1)*(t*t-t+Q(1,5)))
assert P.eval(0)==P.eval(1)==I(P)==I(T*P)==0
MOM=Matrix([[I(T*(one-T)*T**(i+j)) for j in range(2)]for i in range(2)])
assert MOM.det()==Q(1,720)
assert factor(A.resultant(P))==-(s-2)**3*(3*s-4)/50000
E=P.integrate()
F=(T*P).integrate()-T*E
Q5=C.integrate()
assert E==p(t**2*(t-1)**2*(2*t-1)/10)
assert F==p(-t**3*(t-1)**3/30)
assert Q5.eval(0)==Q5.eval(1)==0

D=p((2*(s-1)*t+4-3*s)/(10*(s-2)))
L=p(((6-s)*t**2-3*s*t+3*s-4)/(30*(s-2)))
M=p((10*(12-7*s)*t**2+6*(12*s**2-25*s+8)*t-63*s**2+186*s-136)/(60*(s-2)))
assert D.degree()==1 and L.degree()==M.degree()==2
assert not (P*D-E).rem(A) and not (P*L-F).rem(A) and not (P*M+Q5).rem(A)
assert L.eval(0)==(3*s-4)/(30*(s-2)) and L.eval(1)==-Q(1,30)

G=C*L*(E*L-F*D)+(F-P*L)*(Q5*L+F*M)
assert G.degree()==14
assert G==p(-1/(180*(s-2)))*T**4*(T-one)**4*A**2

# Nominal full Sylvester matrix: valid finite common-root obstruction even
# where one specialized quadratic loses its leading coefficient.
a,b,c=(L.nth(i)for i in (2,1,0))
d,e,f=(M.nth(i)for i in (2,1,0))
S=Matrix([[a,b,c,0],[0,a,b,c],[d,e,f,0],[0,d,e,f]])
assert factor(S.det())==(3*s-4)**2/14400

print("two degree-five predecessor hull moments and endpoint guards: exact")
print("normalized f-height shape and three original action interpolants: exact")
print("new-clock numerator = -t^4 (t-1)^4 A(t)^2 / (180 (sigma-2))")
print("constant and linear centred-action endpoint substitutions: exact")
print("retained-height anchor Sylvester determinant = (3 sigma-4)^2 / 14400")
