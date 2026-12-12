import sympy as s

X,t,p,u,a,S,t0,b0,c0=s.symbols('X t p u a S t0 b0 c0')
num=3*p*p-4*p*(u+t)+6*u*t
urec=p*(3*p-4*t)/(2*(2*p-3*t))
arec=p*t*(3*p-4*t)/(p*p-2*t*t)
assert s.cancel(num.subs(u,urec))==0
assert s.cancel((-t*p*u/((t-p)*(p-2*u)-p*u)).subs(u,urec)-arec)==0
assert s.cancel(num.subs(p,3*t/2)-3*t*t/4)==0
val=s.cancel(((t-p)*(p-2*u)-p*u).subs(u,urec))
assert s.cancel(val+p*(p*p-2*t*t)/(2*(2*p-3*t)))==0
assert s.cancel(6*t0*t0-4*b0*t0+3*c0).subs({b0:-6*t0/(S-4),c0:-2*S*t0*t0/(S-4)}).cancel()==0
print("exact projective matched-clock and forward scale relations")

nodes=s.symbols('x0:3')
l,k,g,d=s.symbols('l k g d',nonzero=True)
for deg,T in ((1,X-l),(2,X*X-g*X+d)):
 w=nodes[:deg+1]
 I=sum(T.subs(X,a)/k*s.prod((X-b)/(a-b)for b in w if a!=b)for a in w)
 assert s.cancel(k*I-T)==0 and s.cancel(s.Poly(s.cancel(I),X).nth(deg)-1/k)==0
F=lambda X:X*(132*X**5-330*X**4+300*X**3-120*X*X+20*X-1)
r=s.symbols('r')
D5=F(X)/X;D5=s.cancel(D5)
assert s.diff(F(X),X).subs(X,0)==-1
assert s.cancel((F(X)-F(r))/(X-r)-s.div(F(X)-F(r),X-r,X)[0])==0
P4=X**4/20-p*X**3/8+p*p*X*X/12
assert s.cancel(120*X*P4-X**3*(6*X*X-15*p*X+10*p*p))==0
assert s.cancel(120*p*P4.subs(X,p)-p**5)==0
print("exact monic interpolation, guarded marker residue, and late W ratio")
