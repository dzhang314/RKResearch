import sympy as s

X,z,t,u,p,a,S=s.symbols('X z t u p a S')
D=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
F=X*D
P6=924*X**6-2772*X**5+3150*X**4-1680*X**3+420*X**2-42*X+1
assert s.diff(P6,X)==42*D and s.expand(s.diff(X*(1-X)*D,X)+P6)==0
J=s.integrate(z*(z-1)*s.div(D.subs(X,z)-D,z-X,z)[0],(z,0,1))
assert s.rem(J*P6-s.Rational(1,42),D,X)==0
assert F.subs(X,1)==1 and s.diff(F,X).subs(X,0)==-1
A=-(1-X)*D
assert s.expand(F-A-D)==0
assert s.integrate(A,(X,0,1))==s.integrate(F,(X,0,1))==s.Rational(1,42)
print("exact endpoint and fixed-interior Cauchy residues")

V=lambda x,r:(x-p)*(r*(x-p/2)+1-p/(2*t))
Q=(t*p*u+((t-p)*(p-2*u)-p*u)*X)/(4*t*(p-2*u))
ru=(2*t-p)/(t*(p-2*u))
assert s.cancel(V(t,-1/t))==s.cancel(V(u,ru))==0
assert s.cancel(Q.subs(X,t)-(t-p)/4)==s.cancel(Q.subs(X,u)+ru*u*(u-p)/4)==0
assert s.expand((3*p*p-4*p*(t+u)+6*t*u).subs(p,2*t)-2*t*(2*t-u))==0
assert s.cancel(V(a,0)-(a-p)*(2*t-p)/(2*t))==0
W4=X**4/20-p*X**3/8+p*p*X*X/12
assert s.expand(s.diff(X*W4,X)-X*X*(X-p)**2/4)==0
assert W4.subs(X,0)==0 and W4.subs(X,p)==p**4/120
print("exact matched inlet and final original-row bridge")

P=(S-4)*X*X+6*X-2*S
assert s.discriminant(P,X)==8*(S-2)**2+4 or s.expand(s.discriminant(P,X)-8*(S-2)**2-4)==0
model=s.cancel(X*P/(2-S))
assert model.subs(X,0)==0 and s.cancel(model.subs(X,1)-1)==0 and s.cancel(model.subs(X,2)+4)==0
assert s.cancel(model.subs(X,S)-S*S*(2-S))==0
print("exact normalized quadratic for the two nonorigin active living clocks")
