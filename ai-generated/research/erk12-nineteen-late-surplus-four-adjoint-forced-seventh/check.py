"""Exact characteristic-zero checks for the original fourth-length host obstruction."""
from pathlib import Path
import hashlib, os, runpy
import sympy as s

x,p,t,u,a,b,lam,chi=s.symbols('x p t u a b lambda chi')
Delta=2*p-4*u
rt=-1/t
ru=(4*t-2*p)/(t*Delta)
Q=s.factor(p*u/(2*Delta)+x/t*((t-p)/4-p*u/(2*Delta)))
Jv=x*(x-p)**2/4
Jt=x*x/3-p*x/2
R0=(4*x-2*p)/p**2
eq=lambda z: s.cancel(z)==0
assert eq(rt-ru-4*(u-t)/(t*Delta))
assert eq(Q.subs(x,t)-(t-p)/4)
assert eq(Q.subs(x,u)+ru*u*(u-p)/4)
assert eq(Q.subs(x,0)-p*u/(2*Delta))
assert eq(Q.subs(x,p)+p*(p-t)*(p-u)/(2*t*Delta))
assert eq(Jt-R0*Jv+x*x*(6*x*x-15*p*x+10*p*p)/(6*p*p))
assert s.discriminant(6*x*x-15*p*x+10*p*p,x)==-15*p*p
beta,h=s.symbols('beta h')
V=(x-p)*(beta*(x-p/2)+h*(1-p/(2*t)))
T=(x-p)*(beta+h*(1/t+4*(x-t)/(t*Delta)))
VA=beta*Jv+h*(x-p)*Q
assert eq(T-R0*V+16*VA/p**2)
assert eq(V.subs({beta:-4*Q/(x*(x-p)),h:1})-p*p*(x-t)*(x-u)/(x*t*Delta))
assert eq(-t*(ru*u+1)/2-p*(u-t)/Delta)
# Direct donor elimination. The unknown h-polynomials only affect the h part.
f=s.symbols('f0:2')
g=s.symbols('g0:2')
j=s.symbols('j0:3')
P1=f[0]+f[1]*x
A1=g[0]+g[1]*x
A2=sum(j[k]*x**k for k in range(3))
rhs1=beta*Jt+h*(P1-p/2)
rhs2=h*(A2-p*A1)
Ht=s.cancel((rhs1-ru*rhs2)/((t-p)*(rt-ru)))
Hu=s.cancel((rhs1-rt*rhs2)/((u-p)*(ru-rt)))
assert eq((t-p)*rt*Ht+(u-p)*ru*Hu-rhs1)
assert eq((t-p)*Ht+(u-p)*Hu-rhs2)
advance=s.cancel((beta*x+h)/2-lam*h*A1-(rt-lam)*Ht-(ru-lam)*Hu)
chiex=(rt-lam)/((t-p)*(rt-ru))+(ru-lam)/((u-p)*(ru-rt))
assert eq(s.diff(advance,beta)-(x/2-chiex*Jt))
assert s.degree(s.cancel(s.diff(advance,h)).as_numer_denom()[0],x)<=2
# The two common-root identities and host derivative discrepancy use no
# calibrated constants of these h-polynomials.
P=x/2-chi*Jt
ratio=-4*Q/(x*(x-p))
assert eq((x-p)*(-ratio*Jt)-4*Q*(x/3-p/2))
assert eq((x-p)*(ratio*P+chi*ratio*Jt)+2*Q)
sp0,sp1,sp2,sp3,dp1,dp2,dp3=s.symbols('sp0 sp1 sp2 sp3 dp1 dp2 dp3')
S3=lam*p*p/6+sp1*(x-p)+sp2*(x-p)**2+sp3*(x-p)**3
DminusH=lam*P.subs(x,p)+dp1*(x-p)+dp2*(x-p)**2+dp3*(x-p)**3
B0=(x-p)*S3-4*Q*(x/3-p/2)
R1=(x-p)*(DminusH-chi*S3)+2*Q
assert s.degree(s.cancel(B0).as_numer_denom()[0],x)<=4
assert s.degree(s.cancel(R1).as_numer_denom()[0],x)<=4
assert eq(B0.subs(x,p)-2*p*Q.subs(x,p)/3)
assert eq(R1.subs(x,p)-2*Q.subs(x,p))
assert eq(s.diff(B0,x).subs(x,p)-(lam*p*p/6+2*p*s.diff(Q,x).subs(x,p)/3-4*Q.subs(x,p)/3))
assert eq(s.diff(R1,x).subs(x,p)-(lam*p/2+2*s.diff(Q,x).subs(x,p)))
wr=s.factor((s.diff(R1,x)*B0-R1*s.diff(B0,x)).subs(x,p))
assert eq(wr-s.Rational(8,3)*Q.subs(x,p)**2)
assert eq(wr-p*p*(p-t)**2*(p-u)**2/(6*t*t*(p-2*u)**2))
# Original unit u=0 forces p=2t; no ratio formula is divided by u.
assert eq(ru.subs(u,0).subs(p,2*t))
assert eq(Q.subs(u,0).subs(p,2*t)+x/4)
assert eq(P.subs(x,0))
assert eq((s.Rational(8,3)*Q.subs(u,0).subs(p,2*t).subs(x,2*t)**2)-s.Rational(2,3)*t*t)
print('Original weighted rows, donor elimination, common quartics and nonzero host Wronskian: passed over characteristic zero.')
print('Unit u=0 separate: p=2t, beta=0, Q=-X/4, both quartics vanish at zero, Wronskian=2t^2/3.')
# Verify pinned legacy source bytes and replay the inlet scalar arithmetic.
W=Path(__file__).resolve().parent
roots=[W.parent,*[Path(z) for z in os.environ.get('RK_M5_INPUT_ROOTS','').split(os.pathsep) if z],W.parents[3]/'rk-main/ai-generated/research']
old={
 'erk12-nineteen-aligned-fifth-localized-four-five/README.md':'3028b863f99ab7a164ade312e6980164c06cbeb2ccf20040ea770f12f60b4ef4',
 'erk12-nineteen-aligned-fifth-localized-four-five/replay.py':'38e0b1621b2b8791592a2e909d27f07188f42fed5836218a7720333704eca617',
 'erk12-nineteen-aligned-fifth-fibre-safe/README.md':'be70067cbcdfb1bb8c4cdea1cfd28b4901da77620453989de45fb9d0d07eedd5',
}
for rel,digest in old.items():
 f=next(root/rel for root in roots if (root/rel).is_file())
 assert hashlib.sha256(f.read_bytes()).hexdigest()==digest
 if rel.endswith('/replay.py'):runpy.run_path(str(f))
print('Four-adjoint late-surplus single-escape chart: K A is not contained in W. Numerical ranks 16,17,18,19 from grades 7 to 10.')
