"""Characteristic-zero exact denominator, factor and height-of-degree audit."""
import sympy as S
x,t,z=S.symbols("Theta rho eta")
A=12*x*x-45*x+40
H=15*(x-2)**2
E=x*A-2*H
D=3*x*x-15*x+20
W=3*x*x*A*A-15*x*A*H+20*H*H
assert S.expand(A-H+D)==0
assert S.expand(W-12*D**2*(4*x*x-15*x+15))==0
assert S.discriminant(D,x)==-15
for p,q in [(A,E),(A,D),(E,D),(E,x*H)]:
    assert S.gcd(p,q)==1
R=S.QQ.frac_field(t,z)
for j in range(3):
    F1=(t*A)**(j+1)*(t*A-t*H)*(t*A-z*H)
    F2=(2*t)**(j+1)*(2*t-t*x)*(2*t-z*x)
    B=16*x*x*H**(2-j)*F1-x**(2-j)*A**3*W*F2
    def L(p):return p**(j+1)*(p-t)*(p-z)
    b=x*A/H
    omega=b**3*(3*b*b-15*b+20)/16
    assert S.cancel(B/(16*x*x*H**5)-(L(t*A/H)-omega*L(2*t/x)))==0
    q,rem=divmod(S.Poly(B,x,domain=R),S.Poly(A*E*D,x,domain=R))
    assert rem.is_zero and q.degree()==9-j
    assert S.factor(q.LC())!=0
print("exact original rational lambda-moment clearing; A·E·D divides all three forms")
print("real D guard discriminant -15; characteristic-zero degrees 9/8/7")
