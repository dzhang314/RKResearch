"""Exact field formula at the only admissible first foreign ghost."""
import sympy as S
r,X=S.symbols("r X")
s=r*r/(r+6); m=X*X+r*X+s
P=X*m; IP=S.integrate(P,X)
R=X*(X-1)*P; IR=S.integrate(R,X)
f=S.rem(S.cancel(IP/X**2),m,X)
j=S.rem(S.cancel(IR/X**2),m,X)
inv=S.invert(f,m,X)
assert S.cancel(S.rem(inv*f,m,X))==1
old=S.cancel(S.rem(inv*j,m,X))
c=S.cancel((IR.subs(X,1)/IP.subs(X,1)-old.subs(X,1))/m.subs(X,1))
F=S.cancel(old+c*m)
assert S.degree(S.fraction(F)[0],X)==2
assert S.cancel(S.rem(F*f-j,m,X))==0
assert S.cancel(F.subs(X,1)*IP.subs(X,1)-IR.subs(X,1))==0
q=(3*r+5)/(2*(r+2))
assert S.cancel(F.subs(X,q)-(r+1)**2/(2*(r+2)*(5*r+6)))==0
assert S.cancel(IP.subs(X,1)-(2*r+3)*(5*r+6)/(12*(r+6)))==0
assert S.cancel(m.subs(X,1)-(r+2)*(2*r+3)/(r+6))==0
print("Exact grade-five interpolation at first ghost: (r+1)^2/[2(r+2)(5r+6)].")
