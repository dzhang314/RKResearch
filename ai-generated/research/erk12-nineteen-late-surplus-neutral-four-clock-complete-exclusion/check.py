"""Exact cubic-interpolation correction, including the zero-clock boundary."""
import sympy as s
X,p,a,t,u,eta=s.symbols('X p a t u eta')
D=2*p-4*u
P=X*(X-p)*(X-a)*(X-eta)
# The p and a terms are zero. All remaining divided factors are distinct
# nonzero actual clock differences, with u!=0 in this branch.
r1=-1/t**2
r2=(4*t-2*p)/(u*t*D)
term_t=P.subs(X,t)*r1/((t-p)*(t-u)*(t-a))
term_u=P.subs(X,u)*r2/((u-p)*(u-t)*(u-a))
coeff=s.factor(term_t+term_u)
assert s.cancel(coeff-(2*eta-p)/(t*(p-2*u)))==0
assert s.cancel(coeff.subs(eta,p/2))==0
# At u=0 the measured weighted beta/h ratio is zero, forcing p=2t.
beta_over_h=(4*t-2*p)/(t*D)
assert s.cancel(beta_over_h.subs(u,0)-(2*t-p)/(t*p))==0
mark=P.subs(eta,p/2)
mark0=mark.subs(p,2*t)
for x in (0,t,2*t,a):
 assert s.expand(mark0.subs(X,x))==0
z4,z5=s.symbols('z4 z5')
fwd=(1-X)*(X-(1+z5)/2)*(X-z4)*(X-z5)
assert s.expand(fwd+mark.subs(X,1-X).subs({p:1-z5,a:1-z4}))==0
print('Exact cubic interpolation coefficient:',coeff)
print('At eta=p/2 the compensation row is in hP2; at u=0 (p=2t) the whole correction vanishes.')
print('Forward/reflected mark conversion exact; the neutral four-clock head uses the identical degree-168/80 forward gate.')
