"""Exact literal missing-edge test with the live original j17 charge."""

import sympy as s

P,t,Q,x,o,S,W=s.symbols("P t Q x omega source W")
r=s.Rational
d,e,k,ell=t-1,P-1,P-t,Q-1
G=2-3*x
R=G/(2*t-3*x)
gamma=x*x/G
alpha=(x-1)*(x-r(1,2))
delta=gamma*S
a=o*e*k/d


def zero(z):
    assert s.cancel(z)==0


E=(
 W-1-(R-1)*e/d-2*(delta+S)*e*k-2*(R/t-1)*a,
 P*W-1-(t*R-1)*e/d-3*(delta+x*S)*e*k-3*(R-1)*a,
 W*e**2-R*d*e-4*(R/t)*d*(t-r(1,2))*a-4*S*alpha*e*k,
)
C,b=s.linear_eq_to_matrix(E,(o,S,W))
zero(s.factor(C.det())-12*P*k*k*(2*x-P)*e*e*(x-t)*(x-1)/(t*(3*x-2*t)))
CO=C.copy()
CO[:,0]=b
zero(s.factor(CO.det())+6*x*x*k*k*e**3*(x-1)/((3*x-2)*(3*x-2*t)))
N=-2*P*t*x+2*P*t+3*P*x*x-2*P*x-t*x
om=-t*x*x*e/(2*P*(2*x-P)*(x-t)*(3*x-2))
src=N/(2*P*(2*x-P)*(3*x-2*t)*(x-t)*(x-1))
w=(-3*P*t*x+2*P*t+6*P*x*x-3*P*x-t*x)/(P*(2*x-P)*(3*x-2*t))
fit={o:om,S:src,W:w}
for z in E: zero(z.subs(fit,simultaneous=True))
print("genuine third-source pencil, including pivots at clock zero",flush=True)

M,J=W/P,(t-P)/e
B,Ed=J+R/t-M*d/e,J+R-W*d/e
Jt,Jp=4*(R/t)*d*(t-r(1,2)),4*M*e*(P-r(1,2))
L=ell*(Q-t)
Z=1+(R-1)*ell/d+2*(delta+(M-1)*o/e+S)*L
T1=2*Q*B-3*Ed
H1=-(R-1)/d+delta*(3-2*Q)+o*(3*(W-1)-2*Q*(M-1))/e+S*(3*x-2*Q)
T2=Jt-Jp*d/e-2*B*ell**2
H2=R+(R-1)*ell/d+2*(delta+(M-1)*o/e+S)*ell**2-Jp*o/e-4*S*alpha
I=-r(1,5)*(Q-t)*(Q-P)/((1-t)*(1-P)) \
  -R*t**3/5*(Q-1)*(Q-P)/((t-1)*(t-P)) \
  +(delta*e*k+(R*t*t-1)*a-W*P**3/5)*(Q-1)*(Q-t)/((P-1)*(P-t))
T4=(J+R*t*t-W*P*P*d/e-2*B*Q**3/5)*L
H4=I-(delta+(W*P*P-1)*o/e)*L+Q**3*Z/5
spec=lambda z:s.factor(z.subs(fit,simultaneous=True))
D=P*P*t*(2*x-P)**2*(3*x-2*t)**2
A=4*P*P*t*(x-1)-6*P*P*x*x+4*P*P*x-8*P*t*x*x+8*P*t*x+12*P*x**3-8*P*x*x-3*t*x*x
f=A*Q+P*t*x*(2*P-x)
m=(Q+2*x)*f+2*t*x*x*(2*P-x)*(P-Q)
zero(spec(T1*H2-H1*T2)+3*(t-P)*(P-Q)*d*f/D)
zero(spec(T1*H4-H1*T4)-3*(t-P)*(P-Q)*(t-Q)*(Q-1)*d*m/(5*D))
print("two independent actual fourth determinants eliminated directly",flush=True)

zero(N.subs(P,x/2)-x*x*(3*x-2*t-2)/2)
zero(f.subs(P,x/2)-3*Q*x**3*(3*x-2*t-2)/2)
U=(Z*T2+2*B*L*H2).subs(fit,simultaneous=True).subs({P:x/2,Q:0},simultaneous=True)
zero(s.factor(U)+2*(x-2*t)*d*(3*x-2*t-2)/(3*x-2*t)**2)
print("impossible cubic score at the forced unit",flush=True)
