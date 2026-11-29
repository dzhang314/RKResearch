import sympy as s
X,u,v,w=s.symbols('X u v w');q=(X-u)*(X-v)*(X-w)
M=s.Matrix([[s.integrate(s.expand(q*X**i),X).subs(X,t)for i in range(3)]for t in (u,v,w)])
d=-u**2*v**2*w**2*(u-v)**3*(u-w)**3*(v-w)**3
assert s.factor(720*M.det()-d)==0
print('720*det(J_u,J_v,J_w on nodal cubic times 1,X,X²) = −u²v²w²(u−v)³(u−w)³(v−w)³.')
