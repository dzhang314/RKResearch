"""Small exact polynomial adjoint identity and forced earlier clock."""
import sympy as S
X,v,t=S.symbols('X v t')
T=lambda j:(1-X)*sum((i+1)*X**i for i in range(j+1))/((j+1)*(j+2))
Q=(X-v)*(2*X-1-v)
f=(1-X)*(X-v)**2
p=S.Poly(2*(X-t)*Q-f,X)
assert not p.eval(v)
assert S.expand(sum(p.nth(j)*T(j)for j in range(4))-f*(X-t))==0
assert S.expand(2*T(2)-(1+3*v)*T(1)+v*(1+v)*T(0)-f/2)==0
assert S.factor((T(1)-v*T(0)).subs(X,v))==(v-1)**2/6
print('Exact denominator-free collision identity and genuine contrast multiplier.')
