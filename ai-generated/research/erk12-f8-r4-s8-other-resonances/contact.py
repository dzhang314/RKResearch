"""Exact contact identity for every real degree-five resonance."""
import sympy as s
R=s.Rational
X,d=s.symbols('X d')
W=X*(1-X)
G=(X-R(1,2))*(66*X**4-132*X**3+84*X*X-18*X+1)/66
dg=s.expand(G.subs(X,d))
q=s.div(s.expand(G-dg),X-d,X)
assert q[1]==0
q=s.expand(q[0])
it=lambda p:s.expand(s.integrate(p,(X,0,1)))
assert all(it(W*G*X**j)==0 for j in range(5))
C=it(W*q)
n=it(W*q*q)
assert s.rem(s.expand(n-C*q.subs(X,d)),dg,d)==0
assert C.subs(d,R(1,2))==R(2,3465)
assert s.gcd(C,dg,d)==1
print('exact degree-five orthogonality and nonzero resonance contact')
print('C(d) =',s.factor(C))
print('gcd(C,G_5)=1; midpoint contact 2/3465')
