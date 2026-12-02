"""Exact stationary live-j17 veto, with direct polynomial cancellation."""

import sympy as s

P,t,Q,x,R,S,W,nu=s.symbols("P t Q x R S W nu")
r=s.Rational
half=r(1,2)
d,e,k=t-1,P-1,P-t
gamma=x*x/(2-3*x)
alpha=(x-1)*(x-half)
D=(2-x)*P*t-3*P*x-3*t*x+6*x*x


def zero(z):
    assert s.cancel(z)==0


E=(
 W-1-(R-1)*e/d-2*(gamma+1)*S*e*k,
 P*W-1-(t*R-1)*e/d-3*(gamma+x)*S*e*k,
 W*e**2-R*d*e-4*alpha*S*e*k,
)
A,b=s.linear_eq_to_matrix(E,(R,S,W))
zero(A.det()+2*k*k*e*e*(x-1)*D/(d*(3*x-2)))
B=A.copy()
B[:,1]=b
zero(B.det()+k*k*e*e/d)
fit={R:(3*x-2*P)*(2*x-1)/D,S:(3*x-2)/(2*(x-1)*D),W:(3*x-2*t)*(2*x-1)/D}
for z in E:
    zero(z.subs(fit))
print("actual stationary third pencil and Cramer guard",flush=True)


def fourth(p,t0,r0,s0,w0,mp):
    d0,e0,l=t0-1,p-1,Q-1
    L=l*(Q-t0)
    delta=gamma*s0
    J=(t0-p)/e0
    B,E=J+r0/t0-mp*d0/e0,J+r0-w0*d0/e0
    Jt,Jp=4*(r0/t0)*d0*(t0-half),4*mp*e0*(p-half)
    Z=1+(r0-1)*l/d0+2*(delta+s0)*L
    T1,H1=2*Q*B-3*E,-(r0-1)/d0+delta*(3-2*Q)+s0*(3*x-2*Q)
    T2,H2=Jt-Jp*d0/e0-2*B*l*l,r0+(r0-1)*l/d0+2*(delta+s0)*l*l-4*s0*alpha
    I=-r(1,5)*(Q-t0)*(Q-p)/((1-t0)*(1-p)) \
      -r0*t0**3/5*(Q-1)*(Q-p)/((t0-1)*(t0-p)) \
      +(delta*e0*(p-t0)-w0*p**3/5)*(Q-1)*(Q-t0)/((p-1)*(p-t0))
    T4,H4=(J+r0*t0**2-w0*p**2*d0/e0-2*B*Q**3/5)*L,I-delta*L+Q**3*Z/5
    return T1*H2-H1*T2,T1*H4-H1*T4,Z*T2+2*B*L*H2


u={P:0,t:3*x/2}
rf,sf,wf=(s.cancel(fit[z].subs(u,simultaneous=True)) for z in (R,S,W))
zero(wf)
F,G,_=fourth(s.Integer(0),3*x/2,rf,sf,wf,s.Integer(0))
Au=9*x*x-8*x+4
f=Au*Q+3*x*x-6*x
m=Au*Q**2+(12*x**3-x*x+2*x)*Q+12*x**3-24*x*x
zero(F+Q*(3*x-2)*f/(3*x**3))
zero(G-Q*(-2*Q+3*x)*(Q-1)*(3*x-2)*m/(30*x**3))
zero(m-(Q+4*x)*f+4*x*(3*x-2)*(2*x-1)*Q)
print("unit third handled by direct two-degree consistency",flush=True)

F,G,V=(s.factor(z.subs(fit,simultaneous=True)) for z in fourth(P,t,R,S,W,W/P))
a=P*t*(-3*x*x+8*x-4)+(P+t)*(-8*x*x+4*x)+12*x**3-6*x*x
b=P*t*x*(2-x)
f=a*Q+b
m=a*Q**2+(2*x*a-(2*x-1)*b)*Q+4*x*b
zero(F+3*(t-P)*(P-Q)*d*f/(P*t*D**2))
zero(G-3*(t-P)*(P-Q)*(t-Q)*(Q-1)*d*m/(5*P*t*D**2))
zero(m-(Q+2*x)*f-2*x*b*(1-Q))
zero(a.subs(x,2)+24*(P+t-3))
zero(V.subs({x:2,Q:0},simultaneous=True)+2*(t-P)*d*(P+t-3)/(P+t-4)**2)
print("nonunit fourth equations and exceptional false unit",flush=True)

v={x:2,P:3-t}
zero(fit[R].subs(v,simultaneous=True)-t)
zero(fit[W].subs(v,simultaneous=True)-(3-t))
zero(fit[S].subs(v,simultaneous=True)-r(1,3))
zero(gamma.subs(x,2)+1)
zero(-r(1,3)+(nu-(t+1)/3)*(Q-1)-r(2,3)*(Q-1)*(Q-t)
     -(nu*(Q-1)-r(1,3)*(Q-1)*(Q-t)-Q**2/3))
print("exact exceptional strict primitive",flush=True)
