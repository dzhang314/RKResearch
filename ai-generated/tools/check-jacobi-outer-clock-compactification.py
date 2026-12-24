"""Exact degree-five inner-clock polynomial in compact exterior coordinates."""
import sympy as s
Z,u,v=s.symbols('Z u v')
D6=s.Poly(s.diff(s.legendre(7,Z),Z),Z).monic().as_expr()
D5=s.Poly(s.diff(s.legendre(6,Z),Z),Z).monic().as_expr()
def A(x):return s.expand(x**6*D6.subs(Z,1/x))
def B(x):return s.expand(x**5*D5.subs(Z,1/x))
N=(u+v)*A(u)*A(v)*D5-D6*(-v**2*(1-u*Z)*B(v)*A(u)+u**2*(1+v*Z)*B(u)*A(v))
Q=s.cancel(N/((u+v)*(u*Z-1)*(v*Z+1)))
assert s.denom(Q)==1 and s.degree(Q,Z)==5
assert Q.subs({u:0,v:0})==-D5
for i,j in [(s.Rational(1,2),s.Rational(3,4)),(s.Rational(1,8),s.Rational(1,3)),(s.Rational(1),s.Rational(8,9))]:
 l,r=-1/j,1/i
 R=lambda q:D5.subs(Z,q)/D6.subs(Z,q)
 k=(r-l)/(R(r)-R(l));t=r-k*R(r)
 T=s.Poly((Z-t)*D6-k*D5,Z)
 assert k>0
 P=s.div(T,s.Poly((Z-l)*(Z-r),Z))[0]
 assert s.Poly(Q.subs({u:i,v:j}),Z).monic()==P
print("Exact compactification polynomial: degree",s.degree(Q,Z),",",len(s.Poly(Q,Z,u,v).terms()),"terms; corner and finite replays passed")
