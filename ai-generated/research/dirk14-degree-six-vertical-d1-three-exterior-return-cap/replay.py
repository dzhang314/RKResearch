"""Exact three-exterior flag with original polar/zero and virtual return."""
from pathlib import Path
from runpy import run_path
from sympy import Poly, Rational as Q, S, symbols, cancel, expand, div

base=Path(__file__).resolve().parent.parent
pre=run_path(str(base/"dirk14-degree-six-vertical-d1-two-exterior-return-cap"/"replay.py"))
r,z,t,H,J,hr,hz,kap,h1,T,R=(pre[k] for k in ("r","z","t","H","J","hr","hz","kap","h1","T","R"))
u=symbols("u")
C=(t-r)*(t-z)
V1=cancel(hr+(t-r)*(hz-hr)/(z-r))
K=lambda p:cancel(Poly(p,t).nth(2)+Poly(p,t).nth(3)*T-kap*p.subs(t,1))
R0=R-kap*h1
b=J((t-u)*C,u)
q=cancel(K((t-u)*C).subs(t,u))
theta=(H-V1.subs(t,u))/C.subs(t,u)
m=cancel(J(V1,u)+theta*J(C,u)+H*(K(V1).subs(t,u)+theta*K(C).subs(t,u)-R0.subs(t,u)))
M=Poly(cancel(C.subs(t,u)*m),H)
D=r*r-6*r*z+z*z
L=5*r*r-22*r*z+5*z*z
cross=u*u*C.subs(t,u)**2*(D*u+2*r*z*(r+z))**2
assert cancel(q*q*M.nth(0)-b*q*M.nth(1)+b*b*M.nth(2)
              +cross/(16*(3*z-r)*(z-3*r)**2*(r-3)))==0
assert cancel(q.subs(u,0)-r*z*(r+z)/(2*(z-3*r)*(r-3)))==0
assert cancel(m.subs({u:0,z:-r})+4*H*H/(r*(r-3)))==0
w=-2*r*z*(r+z)/D
hw=-4*r*r*z*z*(z-3*r)*(r-3)*(r+z)*(r*r-4*r*z+z*z)/(3*D**3)
assert cancel(q.subs(u,w)+r*z*(r+z)*L/(2*(z-3*r)*(r-3)*D))==0
assert cancel(b.subs(u,w)+q.subs(u,w)*hw)==0
e=Poly(cancel(M.as_expr().subs(u,w)-K(C)*(H-hw)**2),H)
assert cancel(K(C)+(3*z-r)/(r-3))==0
assert e.nth(2)==0
assert cancel(e.nth(1)-L*2*r*r*z*z*(z-r)**2*(r+z)/(3*D**3))==0
assert cancel(e.nth(0)-L*8*r**4*z**4*(z-3*r)*(z-r)**2*(r-3)*(r+z)**2*
              (r*r-4*r*z+z*z)/(9*D**6))==0
print("The exact third-exterior square preserves all live guards, and the original zero/polar marks have the claimed exact height.")

V=cancel(V1+(hw-V1.subs(t,w))*C/C.subs(t,w))
W=expand((t-w)*C)
F=cancel(K(V)-R0)
k=cancel(Poly(V,t).nth(2)*(Q(1,3)+Poly(F,t).nth(1)))
U=K(W)
Q3,rem=div(cancel(J(W,t)+V*U),W,t)
assert cancel(rem)==0 and cancel(J(V,t)+V*F-k*W)==0
assert cancel(k+4*r*z*(z-r)**2*(r-3)*(r+z)/(9*(z-3*r)*(3*z-r)**2*D))==0
assert cancel(F*Q3-k*U+t*(D*t+2*r*z*(r+z))/(4*(z-3*r)*(3*z-r)))==0
nu,pool,kappa,mul,JP,offratio=symbols("nu p kappa m JP Roff")
assert expand((JP+nu*(pool+kappa*nu*mul)-nu*(offratio+kappa*nu*mul))-
              (JP+nu*pool-nu*offratio))==0
print("Exact old three-exterior collision polynomial and correction of the actual virtual-return input, for arbitrary affine mark combination.")
