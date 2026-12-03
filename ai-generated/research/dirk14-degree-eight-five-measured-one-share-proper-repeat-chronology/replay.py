import sympy as S

T,s,r,y,z=S.symbols("T s r y z")
J=lambda p,t:S.integrate(p,(T,0,t))
assert S.expand(J((T-s)**2*(T-y),y)+y**2*((y-2*s)**2+2*s*s)/12)==0
assert S.expand(J((T-s)*(T-r),r)-r**2*(3*s-r)/6)==0
assert S.expand(J(T*(T-s)*(T-r),r)-r**3*(2*s-r)/12)==0
p=(T-y)*(T-z)
assert S.factor(J(p,z)*J(T*p,y)-J(T*p,z)*J(p,y))==-y*y*z*z*(y-z)**3/24
print("Original P2/P3 return and two-off determinants pass in both pooled and unreturned timings.")
assert S.expand(S.Matrix([[x**j for x in (s,r,y)]for j in (1,2,3)]).det()-r*s*y*(r-s)*(r-y)*(s-y))==0
assert J(T*(T-r),r)==-r**3/6
assert S.expand(J(T*(T-r)*(T-y),y)-y**3*(2*r-y)/12)==0
print("Origin weighted class pivot and the distinct dead-first s,r,y scalar inlet pass.")
