import sympy as S
x,r,a,u=S.symbols('x r a u');Q=S.Rational
qq=x*(x-1)*(5*x*x-5*x+1);q1=x*(x-1)*(14*x**3-21*x**2+9*x-1)
J=lambda p:S.integrate(p,(x,0,x))
poly=lambda f:S.Poly(f,x)
H=lambda f,rr:S.expand(sum(t*sum(rr**j/Q(k-j)for j in range(k))for (k,),t in poly(f).terms()))
E=lambda f,r,a:S.factor(a*f.subs(x,r)-H(f,r))
f,g=J(qq),J(q1);k=S.factor(g.subs(x,u)/f.subs(x,u))
P=S.factor(q1-k*qq);hp=S.factor(H(P,r));hi=S.factor(H(J(P),r));pp=S.factor(P.subs(x,r));pi=S.factor(J(P).subs(x,r))
assert S.cancel(k-(14*u**2-14*u+3)/(3*(2*u-1)))==0
C=S.factor(hi*pp-hp*pi);assert S.cancel(C-r*(r-1)*(56*r*u**3-84*r*u**2+40*r*u-6*r-49*u**4+70*u**3-31*u**2+4*u)/(270*(2*u-1)**2))==0
R=S.factor(S.solve(S.together(C/(r*(r-1))).as_numer_denom()[0],r)[0]);cp=lambda z:S.factor(z.subs(r,R))
assert S.gcd(S.fraction(cp(pp))[0],S.fraction(cp(hp))[0])==1
al=S.factor(cp(hp)/cp(pp))
F=lambda p:S.factor(E(p,r,a).subs({a:al,r:R},simultaneous=True))
Qbase=x*(x-1)*(x-Q(1,2));Qbase=S.factor(Qbase/S.integrate(x*Qbase,(x,0,1)))
qqf=F(qq);ratio=S.factor(F(Qbase)/qqf)
# Apply the functional only to constant polynomials to avoid expression growth.
g3=S.factor(F(J(Qbase))-ratio*F(J(qq)));puu=S.factor(J(Qbase).subs(x,u)-ratio*f.subs(x,u))
assert S.cancel(g3+7*(2*u-1)*(14*u**2-14*u+3)/(3*(7*u**2-7*u+2)**2))==0
assert S.cancel(puu-245*u**4*(u-1)**4/(14*u**2-14*u+3))==0
small=lambda f:S.Poly(S.fraction(S.factor(f))[0],u).degree()
ss,jj=S.symbols('s jj');j=x*S.Add(*[z*(ss*x)**i for i,z in enumerate([1,-27,225,-825,1485,-1287,429])])
Fmon=[F(x**i) for i in range(8)]
val=S.Poly(j,x);phi=S.factor(sum(z*Fmon[k]for(k,),z in val.terms()))
s6=1-27*ss+225*ss**2-825*ss**3+1485*ss**4-1287*ss**5+429*ss**6
equ=S.factor(phi*puu-g3*j.subs(x,u));qnum,qden=S.fraction(equ);red=S.factor(S.rem(qnum,s6,ss));_,ff=S.factor_list(red);decic=next(v for v,m in ff if S.degree(v,u)==10)
assert S.cancel(red/(7*u*(u-1)*(7*u-3)*(7*u**2-8*u+2)*decic))==1
D1=S.factor(E(J(qq),r,a)*E(q1,r,a)-E(J(q1),r,a)*E(qq,r,a))
D2=S.factor(E(J(qq),r,a)*E(Qbase,r,a)-E(J(Qbase),r,a)*E(qq,r,a))
res=S.factor(S.resultant(D1,D2,a));assert S.factor(res/(r**6*(r-1)**6)).is_Rational and res!=0
print('Exact compatibility, nonzero third contrast coefficient at every off-seed pole, rational pole and branch, and degree-ten first-site equation.')
