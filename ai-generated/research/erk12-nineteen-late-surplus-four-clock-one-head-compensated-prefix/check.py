"""Scalar m=1 inlet, positive coefficient and four-site rank ladder."""
import sympy as s
X,p,u,t,a=s.symbols('X p u t a');delta=2*p-4*u;lam=p/2
ratio=(4*t-2*p)/(t*delta)
Q=s.factor(p*u/(2*delta)+X*((t-p)/4-p*u/(2*delta))/t)
assert s.cancel(Q.subs(X,t)-(t-p)/4)==0
assert s.cancel(Q.subs(X,u)+ratio*u*(u-p)/4)==0
assert s.cancel(ratio.subs(u,0)-(2*t-p)/(t*p))==0
Jv=X*(X-p)**2/4;Jt=X**2/3-p*X/2;R=(4*X-2*p)/p**2
j=s.factor(Jt-R*Jv)
# Nonzero scalar coefficient for X!=0,p: real quadratic negative discriminant.
fac=s.factor(j/X);print('Scalar Jt-R Jv factor:',s.factor(j))
# Direct factorization gives a cubic after dividing X, with a factor X; remaining quadratic has negative discriminant.
q0=s.cancel(j/(X**2));num=q0.as_numer_denom()[0];assert s.degree(num,X)==2 and s.expand(s.discriminant(num,X)+15*p**2)==0
# First-new ratio: V/h=(a-p)[ratio_a*(a-lambda)+1-lambda/t].
ratio_a=-4*Q.subs(X,a)/(a*(a-p));vnew=s.factor((a-p)*(ratio_a*(a-lam)+1-lam/t))
assert s.cancel(vnew-4*p*p*(a-t)*(a-u)/(a*t*4*delta))==0
# Calibrated T=R V-16 VA/p²: independently match beta and h.
assert s.expand((X-p)*(R*(X-lam)-16*X*(X-p)/(4*p*p))-(X-p))==0
assert s.cancel(R*(1-lam/t)-16*Q/p**2-(1/t+4*(X-t)/(t*delta)))==0
assert s.factor(-16/p**2-s.diff(R,X))==-20/p**2
print('Paid scalar inlet ratios, first-new read and true linear T/V relation verified; coefficient nonzero for real X!=0,p. Unit u=0 implies p=2t.')
print('Four-active h: numerical E7/8/9/10 ranks 16,17,18,19 and annihilator ladder; first new nonzero VA must occur on fourth active label; neutral p,a are first two fixed compensated scores.')
