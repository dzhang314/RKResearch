"""Original honest-fourth/fifth affine module algebra, no division at F=0."""
from sympy import Poly, QQ, expand, factor, integrate, symbols
n,r,x,R,l,A,B,b,c,z=symbols("n r x R l A B b c z")
# Honest fourth: N((Y-z) (Y^n)') = lambda r^n on n=3,4,5.
P=(b*(r-z)+c)*n*r+c*(r-z)*n*(n-1)-l*r*r
assert Poly(P,n).degree()<=2 and Poly(P,n).nth(0)==-l*r*r
print('Honest fourth: true normalized j=3,4,5 quadratic has nonzero constant -lambda*r^2')
# Honest fifth: original two moment multipliers, regular adjacent ratios.
q=n*l*(A*n+B)-R*(n*l-1)*(A*(n-1)+B)
assert Poly(q,n).degree()<=2 and expand(Poly(q,n).nth(0)-R*(B-A))==0
assert expand(q.subs(B,A)-A*n*(l*(n+1)-R*(n*l-1)))==0
print('Honest fifth: regular adjacent k=3,4,5 forces r/x=1 without any F(r) division')
# Half case: m1=0, m2=c, m3=3xc, m4=6x²c.
B2=r*r/2; A2=r**3/3-3*x*B2
assert expand(r**4/4-(3*x*A2+6*x*x*B2)-r*r*((r-2*x)**2+2*x*x)/4)==0
print('Honest fifth half branch: exact positive square (r-2x)^2+2x^2')
# The live-comparison sixth-is-zero poly has a nonzero constant.
P=(n*l-1)-b*n*(n*l-1)-c*l*x*n*n
assert Poly(P,n).degree()<=2 and Poly(P,n).nth(0)==-1
T,k=symbols('T k')
assert expand(integrate(T*T*(T-1)*(T-k)**2,(T,0,1))+(k-QQ(3,5))**2/12+QQ(1,300))==0
print('Real terminal-excluding scalar moment is -(k-3/5)^2/12-1/300')
