"""Exact symbolic quotient, paid-unit elimination and Radau disjointness."""
import sympy as s
Q=s.Rational
X,u,v,a,b,t,A,r,g,k,S,e2,e3,y=s.symbols('X u v a b t A rho gamma k S e2 e3 y')
B1=lambda z:(1+2*z)/3
B2=lambda z:(1+2*z+3*z*z)/6
P2=(X-b)*(X-t);P3=(X-a)*P2;P4=(X-v)*P3
K=s.symbols('K0')+k*X;G=K+g*P2+r*P3
co=lambda f,j:s.expand(f).coeff(X,j)
L=-g/2-r*(Q(1,3)+(v+X)/2)
assert not s.expand(co(-B1(X)*G+2*r*P4/3,3)+2*g/3+r*B1(v))
assert not s.expand(co(-B2(X)*G-L*P4,3)+k/2+g*(Q(1,3)+(v+a)/2)+r*B2(v))
assert co(-B1(X)*G+2*r*P4/3,4)==0
assert co(-B2(X)*G-L*P4,5)==co(-B2(X)*G-L*P4,4)==0
D1=A*(1-B1(u))-r
D2=A*(1-B2(u))-g-r*(1+v)
D3=g/4+r*(Q(1,6)+(v+u)/4)
ratio=(3*u-1)/2-v
det=(r*D2/3-D1*D3).subs(g,r*ratio)
assert not s.expand(det-r*(u-1)*(2*A*u-2*A+r)/8)
J=lambda z:z**3-S*z*z+e2*z-e3
M=lambda z:z*z-1+((3*u-1)/2-S)*(z-1)+J(1)/(2*(1-u))
U2=6*u*u-3*(1+S)*u+S+e2
assert not s.cancel(M(u)-J(u)/(2*(1-u))-U2/2)
q=2*(u*u-B2(v))-ratio*(Q(2,3)+v+a)
Z=(X-v)*(X-a)*M(X)-(ratio+X-a)*J(X)
U3=8*u**3-3*(S+3)*u*u+3*(S+1)*u-S+e3
assert co(Z,4)==co(Z,3)==0
assert not s.cancel((co(Z,2)-q).subs(e2,3*(1+S)*u-6*u*u-S)-U3/(2*(u-1)))
J4=s.Poly(y**4-2*y**3+Q(14,11)*y*y-Q(3,11)*y+Q(1,66),y)
de={S:2-y,e2:y*y-2*y+Q(14,11),e3:-y**3+2*y*y-Q(14,11)*y+Q(3,11)}
R=s.Poly(s.resultant(U2.subs(de),U3.subs(de),u),y).rem(J4)
assert R==s.Poly(Q(206,11)*y**3-Q(8524,363)*y*y+Q(1798,363)*y-Q(538,1331),y)
assert R.gcd(J4).degree()==0
print('Exact aggregate-root quotient, physical unit cross-product, and quadratic/cubic disjointness at all four possible Radau y.')
