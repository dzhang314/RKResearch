"""Exact rank-obstruction identities; no floating arithmetic or sampling."""
import sympy as S
x=S.symbols('x');R=S.QQ.algebraic_field(S.sqrt(5));p=lambda z:S.Poly(z,x,domain=R)
X=p(x);one=p(1);zero=p(0);N=X*(X-one)*(X**2-X+p(S.Rational(1,5)))
def ev(a,z):return S.radsimp(S.simplify(a.eval(z))).simplify()
def J(a):
 b=a.integrate();return b-p(b.eval(0))
P=[N,X*N,-X*(X-one)*(2*X-one)*S.Rational(1,180)]
Q=[zero,zero,X-one]
B=[(X-one)*S.Rational(18,5),6*X**2-X*S.Rational(36,5)+p(S.Rational(6,5)),-X**2+X*S.Rational(3,2)-p(S.Rational(1,2))]
for sign in(1,-1):
 rt=sign*S.sqrt(5);u=(5-rt)/10;v=1-u;h2=u**3/6
 fs=[S.S.Zero,(S.S.One+rt)/1800,(S.S.One-rt)/1800,-S.Rational(1,180),S.S.Zero]
 for t,z in zip((0,v,u,1,1),fs):
  for a,q,b in zip(P,Q,B):
   assert S.simplify(ev(a,t)+z*ev(q,t))==0 and S.simplify(ev(J(a),t)+z*ev(b,t))==0
 assert S.simplify(h2)!=0
 print('interpolation at all unhidden inlet sites and all three old output quadratics: embedding',sign)
D=(12*X-p(6))*S.Rational(1,5);U=X**3*(X-one)**2*S.Rational(1,30)
assert (X-one)*D==B[1]-X*B[0]and (X-one)*U==X*J(P[0])-J(P[1])
E=[D*a+U*b for a,b in zip(P,Q)];W=[D*J(a)+U*b for a,b in zip(P,B)]
assert E[0]*W[2]-E[2]*W[0]==-N**2*X**2*(X-one)**2*S.Rational(1,10)
assert ev(D,S.Rational(1,2))==0 and ev(U,S.Rational(1,2))!=0
assert ev(J(N**2),1)==S.Rational(1,15750)
print('exact elimination: -(1/10)*x^4*(x-1)^4*(x^2-x+1/5)^2; midpoint obstruction nonzero')
print('four-clock scalar contradiction: integral of the squared nodal polynomial is 1/15750')
