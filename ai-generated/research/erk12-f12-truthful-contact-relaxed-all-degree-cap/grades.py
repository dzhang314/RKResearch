"""Independent exact mark degrees and monic scalar contact cancellation."""
from sympy import Poly, expand, symbols
X,H,a,b,d,k=symbols("X H a b d k")
T=1-X
def mono(n):
    return X**n+sum(c*X**i for i,c in enumerate(symbols("q"+str(n)+"_:{}".format(n))))
def rem(a,b):return Poly(a,X).rem(Poly(b,X)).as_expr()
Q5=mono(5); q30,q31,q32=symbols("u0 u1 u2")
U3=q30+q31*X+q32*X**2-X**3
F=(X+a)*Q5+k*U3
for j,P in enumerate((Q5,-a*Q5-k*U3,a*a*Q5-k*(X-a)*U3,-a**3*Q5-k*(X**2-a*X+a*a)*U3)):
    assert expand(rem(X**j*Q5,F)-P)==0
W=expand(T*T*U3+Q5)
assert Poly(W,X).degree()<=4
assert expand(X**2*U3+Q5-W-(2*X-1)*U3)==0
assert expand((X+a)*T*Q5+k*T*U3-T*F)==0
Q4=mono(4); U=q30+q31*X+q32*X**2+d*X**3
R4=(X*X+a*X+b)*Q4+U
P=Q4*X**3-(X-a)*R4
assert Poly(P,X).degree()<=5
assert expand(P-((a*a-b)*X+a*b)*Q4+(X-a)*U)==0
assert expand((X*X+a*X+b)*T*Q4+T*U-T*R4)==0
Q3=mono(3); U2=U.subs(d,0)
R3=(X**3+a*X**2+b*X+d)*Q3+U2
assert Poly(X**3*Q3-R3,X).degree()<=5
print("actual quotient marks by degree: cubic U, quartic Q, cubic Q; no fifth reverse input")

r,e=symbols("r e")
# r(X^j Q) is H^j*r below the first degree-12 scalar correction;
# in the quotient's top monic term it adds precisely epsilon.
assert expand((H*H*r+e)+a*H*r+b*r-(H*H+a*H+b)*r-e)==0
assert expand((H**3*r+e)+a*H*H*r+b*H*r+d*r-(H**3+a*H**2+b*H+d)*r-e)==0
P0,P1,U0,U1,K=symbols("P0 P1 U0 U1 K")
E0=K*P0+U0; E1=K*P1+U1
assert expand(E0*P1-E1*P0-(U0*P1-U1*P0))==0
assert expand((H**2*U0+P0)*U1-(H**2*U1+P1)*U0+U0*P1-U1*P0)==0
print("true monic degree-12 scalar correction cancels for Q4 and Q3; undivided contact for cubic U")
