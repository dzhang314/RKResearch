"""Exact affine-source calibration/contact, including a numerical unit."""

import sympy as S

P, t, R, Q, nu, om, W, xi = S.symbols("P t R Q nu om W xi")
half = S.Rational(1, 2)
d, e, k, ell = t-1, P-1, P-t, Q-1
Delta, B0 = R-1, R/t-1


def zero(value):
    assert S.cancel(value) == 0


a = om*e*k/d
col3 = (
    W-1-Delta*e/d-2*B0*a,
    P*W-1-(t*R-1)*e/d-3*Delta*a,
    W*e**2-R*d*e-4*(R/t)*d*(t-half)*a,
)
unit = {P:0,W:0}
for row,rhs in zip(col3, (
    -(t-R)*(1-2*om)/d,
    -t*(1-R)*(1-3*om)/d,
    -R*(4*(t-half)*om-d),
)):
    zero(row.subs(unit)-rhs)
zero((4*(t-half)*om-d).subs(om,half)-t)
zero((4*(t-half)*om-d).subs(om,S.Rational(1,3))-(t+1)/3)
print("actual numerical-unit case, no score division", flush=True)

M, J0 = W/P, (t-P)/e
B, E = J0+R/t-M*d/e, J0+R-W*d/e
Jt, Jp = 4*(R/t)*d*(t-half), 4*M*e*(P-half)
L = ell*(Q-t)
T1 = 2*Q*B-3*E
H1 = -Delta/d+om*(3*(W-1)-2*Q*(M-1))/e
T2 = Jt-Jp*d/e-2*B*ell**2
H2 = R+Delta*ell/d+2*(M-1)*om*ell**2/e-Jp*om/e

at = xi*L
ap = om*L/e-d*at/e
au = nu*ell-at-ap
Wq = 1+Delta*ell/d+2*((M-1)*om*L/e+B*at)
r1, r2 = -half+(nu-Delta/(2*d))*ell, -S.Rational(1,3)+(nu-(t*R-1)/(3*d))*ell
zero(au+(R/t)*at+M*ap-Wq/2-r1)
zero(3*(au+R*at+W*ap-Q*Wq/3-r2)+(T1*xi-H1)*L)
zero(Jt*at+Jp*ap-Wq*ell**2+R*d*ell-(T2*xi-H2)*L)
print("original two independent slopes cancel only by actual tap sum", flush=True)

C0 = R**2*t+2*R*t**2-6*R*t+2*R+t
C1 = R**2*t+8*R*t**2-18*R*t+8*R+t
PN = t*(R-1)*(R*t-1)
zero((2*P*B0-3*Delta)*(R*d+Delta*e)
     +Delta*(4*(R/t)*d*(t-half)-2*B0*e**2)-(PN-P*C0)/t)
zero(C0.subs(R,1)/t-2*d**2/t)
zero(C0.subs(R,1/t)/t-3*d**2/t**2)
measure = {P:PN/C0, W:(R+1)*C0/C1, om:C0/C1}
zero((2*P*B0-3*Delta).subs(P,PN/C0)+Delta*C1/C0)
for row in col3:
    zero(row.subs(measure, simultaneous=True))
gate = (T1*H2-H1*T2).subs(measure, simultaneous=True)
zero(S.factor(gate)-6*(t-R)*(2*R*t-3*R+1)*(C0*Q-PN)**2
     /(t*(R*t-1)*C1**2))
zero((PN/C0).subs(R,1/(3-2*t))-t)
zero((C0/C1).subs(R,t)-S.Rational(1,3))
zero(nu*ell+ell*(Q-t)/3-Q**2/3-r2.subs(R,t))
print("exact contact square and final second-defect match")
