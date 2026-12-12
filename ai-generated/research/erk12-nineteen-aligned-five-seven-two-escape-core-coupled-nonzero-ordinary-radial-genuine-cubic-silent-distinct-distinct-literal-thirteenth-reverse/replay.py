from sympy import symbols, expand, cancel, factor, Poly, div, integrate
y,p,t,u,s,z,A=symbols('y p tau u s z A')
ap=-1/t
au=(2*t-p)/(t*(p-2*u))
Q=(t*p*u+((t-p)*(p-2*u)-p*u)*y)/(4*t*(p-2*u))
assert cancel(Q.subs(y,t)+ap*t*(t-p)/4)==0
assert cancel(Q.subs(y,u)+au*u*(u-p)/4)==0
assert cancel(Q.subs(y,0)-p*u/(4*(p-2*u)))==0
P4=y**4/20-p*y**3/8+p*p*y*y/12
assert cancel(integrate(y*y*(y-p)**2/4,y)/y-P4)==0
assert cancel(P4.subs(y,p)-p**4/120)==0
D5=lambda x:132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
assert expand(D5(1-y)+D5(y))==0
rr=expand(D5(p)*y**3*(6*y*y-15*p*y+10*p*p)-p**5*D5(y))
q,r=div(rr,y-p,y)
assert r==0 and Poly(q,y).degree()==4
assert expand(rr.subs(y,0)-p**5)==0 and expand(q.subs(y,0)+p**4)==0
C=lambda x:6*x*x-15*x+10
assert cancel((C(s)*C(1/s)-1)*s*s-60*(s-1)**4)==0
sp=rr.subs(y,z-p)
red=Poly(sp,p).rem(Poly(p*p-z*p+A,p)).as_expr()
assert Poly(red,p).degree()<=1
print('literal 14 affine reverse row, grade-five scalar primitive and nonzero matched P4(p)=p^4/120 checked')
print('zero-affine second-double gate has degree at most four after the known match factor; reflected zero excluded')
print('orientation is unique via 60(s-1)^4/s^2 and the evaluated match solves an affine equation in the earlier field')
