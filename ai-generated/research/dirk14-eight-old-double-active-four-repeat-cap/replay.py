"""Exact polar primitive and zero-height normal residual."""
from sympy import symbols,Rational as Q,integrate,cancel,discriminant,expand
t,x,p=symbols("t x p")
J=lambda q:integrate(q.subs(t,x),(x,0,t))
H=t*(1-5*t+5*t*t)
F=p+(t-1)/3
k=Q(35,12)
C=cancel((J(H)+H*F)/k)
C3=cancel(C/t)
Cs=(t-1)*C
hs=H-k*C/p
W=35*t*t+(72*p-44)*t+12-36*p
assert cancel(J(Cs)-t*t*(t-1)**2*W/210)==0
assert expand(discriminant(W,t)-16*(324*(p-Q(1,8))**2+Q(175,16)))==0
e=J(hs)
g=(t-1)*(e-hs*J(Cs)/Cs)-J(e)
want=(t-1)*25*t**4*(t-1)**2*(7*t*t-7*t+2)/(30*t*35*C3)
assert cancel(g-want)==0
assert expand(7*t*t-7*t+2-(7*(t-Q(1,2))**2+Q(1,4)))==0
print("Polar primitive has no additional double root; the actual zero-height normal residual has no real separated zero.")
