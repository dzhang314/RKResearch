import sympy as s
X,z,y,t=s.symbols("X z y t")
r0,r1,r2=s.symbols("r0 r1 r2")
R=r0+r1*X+r2*X**2
F=(2-X)*R+(X-1)*(3*X-7)*R.subs(X,2)
assert s.expand((s.diff(F,X)+F).subs(X,2))==0
assert s.expand(F.subs(X,2)+R.subs(X,2))==0
rho=(2-z)*(2-y)/(z*y)
hull=(X-1)*(X-2)*(X-z)*(X-y)
H0=2*z*y
sigma=s.Rational(3,2)+1/z+1/y
I1=s.cancel((1-hull/H0)/X)
I2=s.cancel((1-hull*(1+sigma*X)/H0)/X**2)
assert s.degree(I1,X)<=3 and s.degree(I2,X)<=3
for a in (1,2,z,y):
    assert s.cancel(I1.subs(X,a)-1/a if isinstance(a,s.Expr) else I1.subs(X,a)-s.Rational(1,a))==0
    assert s.cancel(I2.subs(X,a)-1/a**2 if isinstance(a,s.Expr) else I2.subs(X,a)-s.Rational(1,a**2))==0
assert s.cancel((s.diff(I1,X)+I1).subs(X,2)-(1-rho)/4)==0
assert s.cancel((s.diff(I2,X)+I2).subs(X,2)+rho*(1+2*sigma)/8)==0
a0,a1,a2,a3,a4,a5=s.symbols("a0:6")
P=sum(a*X**i for i,a in enumerate((a0,a1,a2,a3,a4,a5)))
Q=sum(a*X**i for i,a in enumerate((a2,a3,a4,a5)))
I=Q+a1*I1+a0*I2
assert s.cancel(4*(s.diff(I,X)+I).subs(X,2)-s.diff(P,X).subs(X,2)+rho*(a1+a0*(1+2*sigma)/2))==0
D=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
assert s.expand(D.subs(X,1-X)+D)==0
M=z**3*(3*z**2-15*z+20)/16
S=(14-3*z**2-3*z)/12
assert s.expand((2-z)*(-3*S)+(z-1)*(3*z-7)+z*(3*z**2-15*z+20)/4)==0
Q4=X*(X-1)*(X-2)*(X-z)
J=s.integrate(Q4,X)
assert s.expand(J.subs(X,2))==-s.Rational(4,15)
assert s.expand(J.subs(X,z)-M*J.subs(X,2))==0
f=X**2*(2-X)
k=X**2*(X-1)*(3*X-7)/3
U=f-4*(X-1)*(X-z)*(X-y)/((2-z)*(2-y))
assert s.cancel(U.subs(X,0)-4/rho)==0
assert s.cancel(s.diff(U,X).subs(X,0)/U.subs(X,0)+1+1/z+1/y)==0
print("fresh model derivative and general constant-term interpolation: exact")
print("repeat model and integrated grade-four seed: exact")
print("fixed marker reflection and uniform cubic derivatives: exact")
