"""Exact rescaling of the unscored-third weighted primitive to the unit tests."""

import sympy as s

p,t,Q,X,a,b,w,bp=s.symbols("P t Q X a b w bp")
G=s.symbols("G")  # stand-in for t**j, to check all four equations at once
L=lambda y:(y-1)*(y-t)
kap=lambda y:p*L(y)/L(p)
Pj=t-p+(p-1)*b*G


def zero(z):
    assert s.cancel(z)==0


# Literal column13 right and t^j coefficient, after clearing t-1.
zero(kap(Q)*(p-1)-Q*(Q-1)-t*(Q-1)*(Q-p)/(p-t))
zero(Q*(t-Q)-kap(Q)*(t-p)-(Q-t)*(Q-p)/(p-1))
rr=Q*(1-p)/(Q-p)
bp0=t*(1-p)*b/(t-p)
ap=rr*(t-p)*a/t
wp=rr*(1-p)*w
zero((wp-ap*bp0).subs(w,a*b))
zero(rr*(Q-t)*(Q-p)/(p-1)-Q*(t-Q))
zero(rr*t*(Q-1)*(Q-p)*b/(p-t)+Q*(Q-1)*bp0)
zero(rr*(p-1)*w+wp)
A=s.Matrix([[1,j+1,t**j,(j+1)*t**j] for j in range(1,5)])
zero(A.det()-t**3*(t-1)**4)
zero(Q**2-p*Q*(Q-1)/(p-1)-Q*(p-Q)/(p-1))
zero(Q**4-2*Q**3+Q**2-Q**2*(Q-1)**2)
print("both genuine numerical-unit cases and the original column13 rescaling",flush=True)

# Keep the genuine nonzero P clock in the column12 source correction.
psi=bp*(t-p)/(t*(1-p))
zero(Pj.subs(b,psi)-(t-p)*(t-bp*G)/t)
rhs=X*(t-X+(X-1)*b*G)-kap(X)*Pj
zero(rhs.subs(b,psi)-(X-p)*(t-X+(X-1)*bp*G)/(1-p))
zero(rhs.subs(b,psi).subs(X,0)+p*(t-bp*G)/(1-p))
D=t*t-4*t+1
qr=-t*(t+1)/D
zero(qr.subs(t,-1))

# Check the actual rescaled determinant, not a numerical sign assumption.
bpf=-(2*t-1)/(t*t*(t-2))
H=[]
for j in range(1,5):
    jv=t**j
    pgv=s.factor(Pj.subs({b:psi,G:jv},simultaneous=True).subs(bp,bpf))
    rv=s.factor(rhs.subs({b:psi,G:jv},simultaneous=True).subs(bp,bpf))
    H.append([X**j,(j+1)*pgv,(j+1)**2*pgv,rv])
d0=-12*X**2*(t-X)*(X-1)*(t-1)**3*(D*(X-qr))**2/(t*(t-2)**3)
zero(s.factor(s.Matrix(H).det(method="domain-ge"))-
     ((t-p)/t)**2*(X-p)*d0/(X*(1-p)))
print("actual column12 determinant transferred with no missing scale or charge",flush=True)
