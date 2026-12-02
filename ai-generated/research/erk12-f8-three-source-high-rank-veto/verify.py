"""Exact three-source boundary rank with no scalar or exterior sign assumptions."""
import sympy as S
X,rho,T,w=S.symbols('X rho T w',nonzero=True)
a=1-rho;k=1-rho/2
K=X*(X-rho)*(2*X-rho)
sources=[K,(2*X/rho-1)*K,((2*X/rho-1)**2-S.Rational(1,3))*K]
J=[S.factor(S.integrate(h,(X,0,1-T)))for h in sources]
P=K.subs(X,1-T)
M=S.Matrix([[f.subs(T,c)for f in J]for c in (a,k,w)])
assert S.factor(M[0,0])==0
assert S.factor(M[1,0]-rho**4/32)==0
assert S.factor(M[0,1]+rho**4/30)==0
assert S.factor(J[2]-P**2/(3*rho**2))==0
assert S.factor(M.det()-rho**6*P.subs(T,w)**2/2880)==0
print('Three true source boundary reads have determinant rho^6 P(w)^2/2880, nonzero off all contacts')
