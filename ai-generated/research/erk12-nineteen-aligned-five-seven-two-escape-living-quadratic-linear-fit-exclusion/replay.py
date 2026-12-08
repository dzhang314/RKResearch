import sympy as S
X,t,u,p,a,r,s=S.symbols('X t u p a r s')
def need(value,label):
    if not bool(value): raise RuntimeError(label)
def ident(expr,label):
    need(S.cancel(expr)==0,label)
def eqs(P):
    return (-P(t)*u*(p-2*u)-t*P(u)*(2*t-p),
        -P(t)*p*p*(p-2*u)-t*P(p)*(3*p*p-4*p*(u+t)+6*u*t),
        -P(t)*a*a*(a-p)*(p-2*u)+t*P(a)*(t*p*u+((t-p)*(p-2*u)-p*u)*a))
F0=p*p-2*p*(t+u)+3*t*u
F2=-2*a*a*p*p+3*a*a*p*t+4*a*a*p*u-6*a*a*t*u+2*a*p**3-2*a*p*p*t-4*a*p*p*u+7*a*p*t*u-2*p*p*t*u
E0,E1,E2=eqs(lambda x:x-2*p/3)
ident(E0+S.Rational(2,3)*(t-u)*F0,'linear factor 0')
ident(E1-S.Rational(2,3)*p*(p-t)*F0,'linear factor 1')
ident(E2-(t-a)*F2/3,'linear factor 2')
ident(S.resultant(F0,F2,u)-p*t*(2*p-a)*((3*t-2*p)*a+p*p-2*p*t),'linear determinant')
ident(((3*t-2*p)*a+p*p-2*p*t)-(3*t-2*p)*(a-u)-F0,'distinctness')
print('all three linear ratio factors and actual determinant PASS')
D=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
E=5280*X**4-7200*X**3+3360*X*X-600*X+31
Er=5280*X**4-24480*X**3+42240*X*X-32160*X+9121
ident(D.subs(X,2*X)-32*D-E,'quartic')
ident(E.subs(X,S.Rational(3,2)-X)-Er,'reflected quartic')
res=S.resultant(E,Er,X)
need(res==11563302360974998162636800000 and S.gcd(E,Er)==1,'fixed resultant')
print('opposed quartics resultant',res)
E0,E1,E2=eqs(lambda x:x*x-s*x+r)
A0=(-p+2*s)*t-2*r
F0=r*(p-2*t)+u*A0
F2=u*(-a*a*p*t-2*a*a*r+2*a*a*s*t+2*a*p*r-a*p*s*t-2*a*r*t+p*r*t)-a*p*(-a*p*t-a*r+a*s*t+p*r-r*t)
ident(E0-(t-u)*F0,'quadratic factor 0')
ident(E2-(t-a)*F2,'quadratic factor 2')
G2=a*p*p-a*p*s+2*a*r-p*r
H2=a*A0+r*(p-2*t)
ident(S.resultant(F0,F2,u)-t*G2*H2,'quadratic determinant')
ident(H2-(a-u)*A0-F0,'quadratic actual distinctness')
ans={s:3*p*p/(2*(2*p-a)),r:a*p*p/(2*(2*p-a))}
ident((3*p*p-4*p*s+6*r).subs(ans,simultaneous=True),'quadratic primitive parameter')
ident(G2.subs(ans,simultaneous=True),'quadratic second clock parameter')
ident((s*s-4*r).subs(ans,simultaneous=True)-p*p*(8*(a-p)**2+p*p)/(4*(2*p-a)**2),'quadratic discriminant')
print('quadratic two-clock parameters and positive discriminant PASS')
