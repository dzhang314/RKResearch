"""Independent exact polynomial checks for the actual chronology proof."""
from sympy import Matrix, Poly, QQ, Rational as Q, cancel, expand, factor, gcd, integrate, symbols
x,h,a,b,c=symbols('x h a b c')
J=lambda u:integrate(u,x).expand()
I=lambda u,y:J(u).subs(x,y)
P=x*x-Q(6,5)*x+Q(3,10)
j1=J(x*P); j2=J(x*x*P)
assert j1==expand(x*x*(x-1)*(5*x-3)/20)
assert j2==expand(x**3*(x-1)*(2*x-1)/10)
assert gcd(j1,P)==1
assert j1.subs(x,1)==j2.subs(x,1)==0
assert P.subs(x,0)==Q(3,10) and P.subs(x,1)==Q(1,10)
assert Matrix([[Q(1,2),Q(1,3)],[Q(1,3),Q(1,4)]]).det()==Q(1,72)
L=(8*x-2)/5
assert Poly(j2-L*j1,x,domain=QQ).rem(Poly(P,x,domain=QQ)).is_zero
assert J(j1)==expand(x*j1-j2)
Qp=a+b*x+c*x*x
R=expand(Qp*P-j1)
phi=b+(c+1)*L-x
assert Poly(a*J(P)-J(R)-phi*R,x).rem(Poly(P,x)).is_zero
assert expand(R.subs(x,1)-a*P.subs(x,1))==(b+c)/10
q=Q(7,8)
assert L.subs(x,q)==1
assert expand(phi.subs(x,q)-(Qp.subs(x,1)-Qp.subs(x,0)))==Q(1,8)
assert factor(cancel(I(x*(x-1)*P,h)))==h*h*(h-1)**2*(4*h-3)/20
print("Exact true-mark ratio L=(8X-2)/5, unique late dirty q=7/8")
print("Exact fourth polynomial primitive requires q=1; guard residual 1/8")
