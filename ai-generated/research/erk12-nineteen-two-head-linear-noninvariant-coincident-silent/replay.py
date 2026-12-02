"""Check the original live-source late contact and its coincident silent exit."""

import sympy as S

P, t, Q, x = S.symbols("P t Q x")
omega, source, W, delta, xi = S.symbols("omega source W delta xi")
half = S.Rational(1, 2)
R = 1/(3-2*t)
d, e, k = t-1, P-1, P-t
ell = Q-1
L = ell*(Q-t)


def zero(value):
    assert S.cancel(value) == 0


def associates(left, right):
    quotient = S.cancel(left/right)
    assert quotient.is_Rational and quotient != 0


def specialize(value, **kwargs):
    return S.factor(value.subs({globals()[key]: val for key, val in kwargs.items()}))


a = omega*e*k/d
column14 = (
    W-1-2*(R+(delta+source)*k)*e-2*(R/t-1)*a,
    P*W-1-3*(R+(delta+source*x)*k)*e-3*(R-1)*a,
    W*e**2-R*d*e-4*(R/t)*d*(t-half)*a-4*source*(x-1)*(x-half)*e*k,
)

J0, M = (t-P)/e, W/P
B = J0+R/t-M*d/e
E = J0+R-W*d/e
Jt, Jp = 4*(R/t)*d*(t-half), 4*M*e*(P-half)
Z0 = 1+2*R*ell+2*(delta+(M-1)*omega/e+source)*L
T1 = 2*Q*B-3*E
H1 = -2*R+delta*(3-2*Q)+omega*(3*(W-1)-2*Q*(M-1))/e+source*(3*x-2*Q)
T2 = Jt-Jp*d/e-2*B*ell**2
H2 = R+2*R*ell+2*(delta+(M-1)*omega/e+source)*ell**2-Jp*omega/e-4*source*(x-1)*(x-half)
Fp = (R+delta*k)*e+(R*t**2-1)*a-W*P**3/5
F = (
    -S.Rational(1, 5)*(Q-t)*(Q-P)/((1-t)*(1-P))
    +(R*d-R*t**3/5)*(Q-1)*(Q-P)/((t-1)*(t-P))
    +Fp*(Q-1)*(Q-t)/((P-1)*(P-t))
)
T4 = (J0+R*t**2-W*P**2*d/e-2*B*Q**3/5)*L
H4 = F-(R+(delta+(W*P**2-1)*omega/e)*(Q-t))*ell+Q**3*Z0/5

# Derive the next three rows directly from the original marked equations
# after solving only the two paid adjoint advances. No pivot of T1,T2,T4.
at = xi*L
ap = omega*L/e-d*at/e
au = (R+delta*(Q-t))*ell-at-ap
Wq = Z0+2*B*L*xi
zero(au+(R/t)*at+M*ap-Wq/2+half+source*L)
zero(3*(au+R*at+W*ap-Q*Wq/3+S.Rational(1, 3)+source*x*L)
     +(T1*xi-H1)*L)
zero(Jt*at+Jp*ap-Wq*ell**2+R*d*ell+4*source*(x-1)*(x-half)*L
     -(T2*xi-H2)*L)
zero(au+R*t**2*at+W*P**2*ap-Q**3*Wq/5-F-(T4*xi-H4))
print("original marked and exact two-advance contacts verified", flush=True)

# True nonzero source x=P, head silent delta=0.
C, rhs = S.linear_eq_to_matrix([z.subs({x:P,delta:0}) for z in column14],
                              (omega,source,W))
D = 2*P**2*t-P**2-6*P*t+6*t
det = S.factor(C.det())
zero(det-2*P*(t-P)**2*e**2*D/(t*(2*t-3)))
Csource = C.copy()
Csource[:,1] = rhs
zero(Csource.det()-6*k**3*e**2/(t*(2*t-3)**2))
op = -t*(2*P-3)/(2*D)
sp = 3*k/(P*(2*t-3)*D)
wp = -(-12*P**3+2*P**2*t**2+17*P**2*t+9*P**2-12*P*t**2-9*P*t+6*t**2)/(P*(2*t-3)*D)
measured = {omega:op, source:sp, W:wp, x:P, delta:0}
for z in column14:
    zero(z.subs(measured, simultaneous=True))
print("coincident column: exact regularity and all Cramer equations verified", flush=True)


def meas(value):
    return S.factor(value.subs(measured, simultaneous=True))


g3 = meas(T1*H2-H1*T2)
g4 = meas(T1*H4-H1*T4)
mu = -P**2*t*(2*t-3)**2*D**2/(3*(t-P)*(P-Q)*d)
f = S.cancel(mu*g3)
m = S.cancel(5*mu*g4/((t-Q)*(Q-1)))
assert S.Poly(f,Q,P,t).degree(Q) == 1
assert S.Poly(m,Q,P,t).degree(Q) == 2
lead, constant = S.Poly(f,Q).all_coeffs()
Lr = 4*P**2*t-2*P**2-6*P*t+9*P-6*t
associates(S.resultant(f,m,Q), P**2*t*(t-P)*(2*t-3)*D**2*lead*Lr)
associates(S.resultant(lead,constant,t), P**13*(2*P-3)**8*(2*P-1))
zero(constant.subs(P,S.Rational(3,2))-27*t*(2*t-3)**2/4)
zero(constant.subs(P,half)-t*(2*t-1)*(10*t-3))
zero(lead.subs(P,half)+(2*t-1)*(76*t**2-84*t+3)/8)
assert lead.subs({P:half,t:S.Rational(3,10)}) != 0
print("both padded projections and all leader losses verified", flush=True)

Dr = 2*P**2-3*P-3
tr = P*(2*P-9)/(2*Dr)
zero(Dr.subs(P,S.Rational(9,2))-24)
for p,r in ((half,half),(S.Rational(3,2),S.Rational(3,2)),
            (-S.Rational(3,2),S.Rational(3,2))):
    zero(tr.subs(P,p)-r)
zero(f.subs(t,tr)-36*P**3*Q*(2*P-3)**4*(2*P-1)/Dr**3)

def at_unit(value):
    return S.factor(meas(value).subs(Q,0).subs(t,tr))

J = 2*P**2+3*P-6
zero(at_unit(T1))
zero(at_unit(T2)-2*P*(2*P-1)*J/((2*P+3)*Dr))
zero(at_unit(Z0*T2+2*B*L*H2)
     -3*P*(2*P-1)**2*J/((2*P-3)*(2*P+3)**2*Dr))
zero(at_unit(H2)+P*(16*P**2-38*P-9)/(3*(2*P-3)*(2*P+3)))
zero(S.rem(16*P**2-38*P-9,J,P)-(39-62*P))
zero(J.subs(P,S.Rational(39,62))+S.Rational(3192,961))
print("unit score impossible, including the failed cubic pivot")
