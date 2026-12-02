"""Exact live-j17 charge test for a zero second retained ordinary mark."""

import sympy as s

P,t,Q,x,X=s.symbols("P t Q x X")
r=s.Rational
d,e,k,ell=t-1,P-1,P-t,Q-1
G=2-3*x
chi=1/x-r(3,2)
gamma=x*x/G
al=(x-1)*(x-r(1,2))
H=3*e**2-4*(x-r(1,2))*(P-r(3,2))
S=-e/(2*d*(x-1)*H)
W=-2*(x-r(1,2))*k/(d*H)
om=(2*x-1)*(2*P-3*x)/(G*H)
delta=gamma*S
a=om*e*k/d


def zero(z):
    assert s.cancel(z)==0


def assoc(u,v):
    a,b=(s.Poly(z,P,t,x,domain=s.QQ) for z in (u,v))
    assert not a.is_zero and not b.is_zero
    assert a==b.mul_ground(a.LC()/b.LC())


zero(gamma-x/(2*chi))
zero((2*x/3)*chi-x*(chi+r(1,2))+r(1,3))
for z in (
    W-1+e/d-2*(delta+S)*e*k+2*a,
    P*W-1+e/d-3*(delta+x*S)*e*k+3*a,
    W*e**2-4*S*al*e*k,
):
    zero(z)
print("genuine compensated slope and exact third-column fits",flush=True)

L=ell*(Q-t)
M,J=W/P,(t-P)/e
B,E=J-M*d/e,J-W*d/e
Jp=4*M*e*(P-r(1,2))
Z=1-ell/d+2*(delta+(M-1)*om/e+S)*L
T1=2*Q*B-3*E
H1=1/d+delta*(3-2*Q)+om*(3*(W-1)-2*Q*(M-1))/e+S*(3*x-2*Q)
T2=-Jp*d/e-2*B*ell**2
H2=-ell/d+2*(delta+(M-1)*om/e+S)*ell**2-Jp*om/e-4*S*al
I=-r(1,5)*(Q-t)*(Q-P)/((1-t)*(1-P)) \
  +(delta*e*k-a-W*P**3/5)*(Q-1)*(Q-t)/((P-1)*(P-t))
T4=(J-W*P**2*d/e-2*B*Q**3/5)*L
H4=I-(delta+(W*P**2-1)*om/e)*L+Q**3*Z/5
f=s.cancel(-P*d*H*H*s.factor(T1*H2-H1*T2)/(3*(t-P)*(P-Q)))
m=s.cancel(5*P*d*H*H*s.factor(T1*H4-H1*T4)/((t-P)*(P-Q)*(t-Q)*(Q-1)))
assert s.Poly(f,Q,P,t,x).degree(Q)==1
assert s.Poly(m,Q,P,t,x).degree(Q)==2
a0,b0=s.Poly(f,Q).all_coeffs()
m2,m1,m0=s.Poly(m,Q).all_coeffs()
assoc(s.resultant(a0,b0,P),x*x*(2*x-1)**5)
assoc(m2*b0*b0-m1*b0*a0+m0*a0*a0,P*(x-P)*(P-1)*(2*x-1)*(-3*P+4*x+1)*H*a0)
print("original fourth padded-resultant and leader guards",flush=True)

score_num=Z*T2+2*B*L*H2
p0=(4*x+1)/3
zero(f.subs(P,p0)+2*(2*x-1)**2*Q/3)
zero(score_num.subs({P:p0,Q:0})-2*t*(-3*t+4*x+1)/(3*d))

D=x*x-4*x+1
K=5*x*x-14*x+5
qq=-x*(x+1)/D
zero(H.subs(P,x)+x*(x-2))
zero(f.subs(P,x)-x*(D*Q+x*(x+1)))
at=lambda z:s.factor(z.subs({P:x,Q:qq},simultaneous=True))
zero(at(T2)-2*(x-t)*(2*x-1)**2*K/(x*(x-2)*D**2))
E1=10*x**3-33*x*x+24*x-5
E0=3*x**5-27*x**4+67*x**3-52*x*x+13*x
zero(at(H2)-2*(2*x-1)**2*(E1*t+E0)/(x*d*(x-2)**2*(3*x-2)*D**2))
zero(s.rem(E1*t+E0,K,x)-3*(211*x+5)/625)
assert K.subs(x,-r(5,211))!=0
Wq=D*(t*D+x*x+x)/(x*d*(x-2)*K)
zero(at(Z+2*B*L*H2/T2)-Wq)
print("false unit and exceptional cubic pivot checked",flush=True)

Ex,Lx=X-1,(X-1)*(X-t)
ww,mm,src,oo,dt=(at(z) for z in (W,M,S,om,delta))
Mq=Wq/qq
A=s.Matrix([
 [d,x-1,qq-1,0,oo*Lx],
 [-1,mm-1,Mq-1,-r(1,2),-r(1,2)+Ex/(2*d)-(dt+src)*Lx],
 [-1,ww-1,Wq-1,-X/3,-r(1,3)+Ex/(3*d)-(dt+x*src)*Lx],
 [0,mm*(x-1)*(x-r(1,2)),Mq*(qq-1)*(qq-r(1,2)),-Ex**2/4,-src*al*Lx],
 [-1,ww*x*x-1,Wq*qq*qq-1,-X**3/5,s.factor(I.subs({P:x,Q:X},simultaneous=True))-dt*Lx],
])
detref=-(t-X)*(x-X)*(X-1)*(x-t)*(x-1)**3*(2*x-1)*D**2*(X-qq)**2*(t-qq) \
       /(10*x**3*d**2*(x-2)**2*(x+1)*K)
zero(s.factor(A.det(method="domain-ge"))-detref)
print("nonzero actual fifth determinant with live quadratic source",flush=True)
