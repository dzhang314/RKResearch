"""Exact Cauchy and chronological first-head scalar normalizations."""
import sympy as S
X,q,d,x,u,v,p=S.symbols("X q d x u v p")
H=(X-d)*(X-x)*(X-u)*(X-v)
L=(X-d)*(X-x)
F=(X-u)*(X-v)
assert S.cancel(L/H-1/F)==0
assert S.cancel(sum(1/(S.diff(F,X).subs(X,w)*(q-w)) for w in (u,v))-1/F.subs(X,q))==0
I=S.integrate(X*(X-p)*(X-q),X)
assert S.expand(I.subs(X,q)-I.subs(X,0)-q**3*(2*p-q)/12)==0
tap=p**3/(6*d*(p-d))
g=d**3/6
hp=d**2*p**3/(36*(p-d))
assert S.cancel(g*tap-hp)==0
assert S.cancel((p+d)*p**3/3-d*p*p**2/2-p**4/4-hp*3*(p-d)*(p-2*d)/d**2)==0
print("Cauchy factors, anchored cubic primitive and first-head coefficient normalize exactly")
