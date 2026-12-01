"""Exact saturated fourth-receiver cubic and the quarter branch."""
import sympy as S
p,t,r,s,k,Y=S.symbols('p t r s k Y')
a=(p,t,r)
sig1=p+t+r; sig2=p*t+p*r+t*r; sig3=p*t*r
eq=lambda f,g=0:S.cancel(f-g)==0
M=S.Matrix([[x**m*(x+(m+1)*k*(s-x))for x in a]+[s**(m+1)]for m in range(1,5)])
F=(1-3*k)*(1-4*k)*(1-5*k)*sig3+2*k*(1-4*k)*(1-5*k)*s*sig2+6*k*k*(1-5*k)*s*s*sig1+24*k**3*s**3
guard=p*r*s*s*t*(p-r)*(p-s)*(p-t)*(r-s)*(r-t)*(s-t)
assert eq(M.det(method='domain-ge'),guard*F)
assert eq(F.subs(k,0),sig3)
assert eq(F.subs(k,S.Rational(1,5)),24*s**3/125)
assert eq(F.subs(k,S.Rational(1,4)),3*s*s*(4*s-sig1)/32)
print('saturated exact fourth-receiver cubic; k=0 and k=1/5 impossible, k=1/4 forces 4s=p+t+r')
A=M[:3,:3].subs(k,S.Rational(1,4))
assert eq(A.det(),3*p*r*t*s**3*(p-r)*(p-t)*(r-t)/8)
card=lambda j:S.prod((s-h)/(j-h)for h in a if j!=h)
rr=S.Matrix([(s/j)*card(j)for j in a])
assert all(eq(v,w)for v,w in zip(A*rr,[s**2,s**3,s**4],strict=True))
assert eq((M[3,:3].subs(k,S.Rational(1,4))*rr)[0].subs(s,sig1/4),(sig1/4)**5)
assert S.integrate(Y*(Y-1)*(1-Y),(Y,0,1))==-S.Rational(1,12)
print('quarter branch has unique R_s/R_j=s/y_j, later pure-clock induction contradicts paid integral -1/12')
