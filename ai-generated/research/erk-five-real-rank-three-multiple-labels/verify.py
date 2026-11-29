"""Exact scalar checks, including both orientations of the three-site quadrature."""
import sympy as S
X,a,h,s,p,q,y,v=S.symbols('X a h s p q y v')
J=lambda f:S.integrate(f,(X,0,X))
I=lambda f:S.integrate(f,(X,0,h))
f=sum(S.Symbol('f'+str(j))*X**j for j in range(4))
M=S.Matrix([[S.diff(expr,S.Symbol('f'+str(j)))for j in range(4)]for expr in [f.subs(X,0),f.subs(X,a),J(f).subs(X,a)]])
null=M.nullspace();assert len(null)==1
F=S.factor(J(sum(u*X**j for j,u in enumerate(null[0]))));assert S.factor(F-X**2*(X-a)**2/4)==0
P=X**2-6*X/5+S.Rational(3,10)
H=S.factor(J(X*P));assert H==X**2*(X-1)*(5*X-3)/20 and S.gcd(P,H)==1
N=X*(X-1)*(X-s);f=S.cancel(I(N)/h**2);g=S.cancel(I(X*N)/h**3)
res=S.factor(S.resultant(f,g,h));assert S.factor(res+s*(5*s**2-14*s+5)/86400)==0
K=lambda x:S.factor((1+s)*x**3/3-s*x**2/2-x**4/4)
assert S.factor(K(S.Integer(1))-(1-2*s)/12)==0 and S.factor(K(s)-s**3*(s-2)/12)==0
for r in [S.Rational(1,2),S.Integer(2)]:assert (5*s*s-14*s+5).subs(s,r)!=0
rr=[y+p*v-q**2/2,2*p*y/3+p*p*v-q**3/3,p*p*y/2+p**3*v-q**4/4]
w=S.solve(rr[:2],[y,v],dict=True)[0];assert S.factor(rr[-1].subs(w)+q*q*(q-p)**2/4)==0
assert all(S.factor(w[v].subs(q,j))==0 for j in [0,p])
print('double-port alias primitive:',F)
print('four-label local marked primitive:',H,'gcd=1')
print('anchored scalar eliminant:',res,'triple intercepts:',K(S.Integer(1)),K(s))
print('two-singleton last clean pressure:',S.factor(rr[-1].subs(w)))
