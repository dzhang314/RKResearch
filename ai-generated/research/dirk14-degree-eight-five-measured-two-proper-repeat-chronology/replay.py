import sympy as S

T,s,r,y,z=S.symbols("T s r y z")
J=lambda f,t:S.integrate(f,(T,0,t))
p=(T-s)*(T-r)
assert S.expand(J(p,r)-r**2*(3*s-r)/6)==0
assert S.expand(J(T*p,r)-r**3*(2*s-r)/12)==0
assert S.expand(J(T*p,s)-s**3*(2*r-s)/12)==0
assert S.expand(J(T*(T-r)*(T-y),y)-y**3*(2*r-y)/12)==0
q=(T-y)*(T-z)
assert S.factor(J(q,z)*J(T*q,y)-J(T*q,z)*J(q,y))==-y*y*z*z*(y-z)**3/24
assert S.expand(J((T-s)**2*(T-y),y)+y**2*((y-2*s)**2+2*s*s)/12)==0
print("Actual two-repeat pooled return primitives and the literal two-singleton determinant verified.")
