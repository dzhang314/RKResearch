"""Exact invariant-eighth marked-tail eliminants, including all leader losses."""

import sympy as S

P, t, R, W, Q = S.symbols("P t R W Q")
half = S.Rational(1, 2)


def zero(x):
    assert S.cancel(x) == 0


def associates(x, y):
    k = S.cancel(x/y)
    assert k.is_Rational and k != 0


def polys(t, R, P, W, delta, omega, determinants=True):
    # W is nonzero in this packet, so P is genuinely nonzero.
    d, e, ell = t-1, P-1, Q-1
    J = (t-P)/e
    M, Delta = W/P, R-1
    B = S.factor(J+R/t-M*d/e)
    E = S.factor(J+R-W*d/e)
    Jt = 4*(R/t)*d*(t-half)
    Jp = 4*M*e*(P-half)
    Z0 = 1+Delta*ell/d+2*(delta+(M-1)*omega/e)*ell*(Q-t)
    T1 = 2*Q*B-3*E
    H1 = -Delta/d+delta*(3-2*Q)+omega*(3*(W-1)-2*Q*(M-1))/e
    T2 = Jt-Jp*d/e-2*B*ell**2
    H2 = R+Delta*ell/d+2*(delta+(M-1)*omega/e)*ell**2-Jp*omega/e
    a_tP = omega*e*(P-t)/d
    a_uP = (R+delta*(P-t))*e-a_tP
    v_u = -S.Rational(1, 5)
    v_t = R*d-R*t**3/5
    v_P = a_uP+R*t*t*a_tP-W*P**3/5
    F = (v_u*(Q-t)*(Q-P)/((1-t)*(1-P))
         + v_t*(Q-1)*(Q-P)/((t-1)*(t-P))
         + v_P*(Q-1)*(Q-t)/((P-1)*(P-t)))
    T4 = (J+R*t*t-W*P*P*d/e-2*B*Q**3/5)*ell*(Q-t)
    H4 = F-(R+(delta+(W*P*P-1)*omega/e)*(Q-t))*ell+Q**3*Z0/5
    if determinants:
        return (S.factor(T1*H2-H1*T2), S.factor(T1*H4-H1*T4), T2, H2, Z0, B)
    return (None, None, T2, H2, Z0, B)


d, e, k = t-1, P-1, P-t
Delta, B0 = R-1, R/t-1
C0 = R**2*t+2*R*t**2-6*R*t+2*R+t
C1 = R**2*t+8*R*t**2-18*R*t+8*R+t
PN = t*(R-1)*(R*t-1)

# This branch is the *sA slope* delta=0, not Delta=R-1.
zero((2*P*B0-3*Delta)*(R*d+Delta*e)
     +Delta*(4*(R/t)*d*(t-half)-2*B0*e**2) - (PN-P*C0)/t)
PP = PN/C0
WR, OR = (R+1)*C0/C1, C0/C1
zero(2*PP*B0-3*Delta+Delta*C1/C0)
aP = OR*(PP-1)*(PP-t)/d
zero(WR-1-Delta*(PP-1)/d-2*B0*aP)
zero(PP*WR-1-(t*R-1)*(PP-1)/d-3*Delta*aP)
zero(WR*(PP-1)**2-R*d*(PP-1)-4*(R/t)*d*(t-half)*aP)
g3, *_ = polys(t, R, PP, WR, S.Integer(0), OR)
zero(S.factor(g3)-6*(t-R)*(2*R*t-3*R+1)*(C0*Q-PN)**2
     /(t*(R*t-1)*C1**2))
zero(PP.subs(R, 1/(3-2*t))-t)
zero(OR.subs(R, t)-S.Rational(1, 3))
print("zero slope: exact contact square and the two contradictory forks", flush=True)

# H != 0: solve the three measured equations at physical 14.
H = -3*P**2+4*P*t+4*P-6*t
Nw = e*R*t*(t-2)+k*(2*t-1)
Nd = P*C0-PN
No = t*(P*(2*R*t-3*R+1)-3*R*t+4*R-1)
WR, DR, OR = Nw/(d*H), Nd/(2*R*d*d*H), No/(2*R*d*H)
aP = OR*e*k/d
zero(WR-1-Delta*e/d-2*DR*e*k-2*B0*aP)
zero(P*WR-1-(t*R-1)*e/d-3*DR*e*k-3*Delta*aP)
zero(WR*e*e-R*d*e-4*(R/t)*d*(t-half)*aP)

g3, g4, *_ = polys(t, R, P, WR, DR, OR)
f = S.factor(S.cancel(P*t*d*H**2*g3/(3*(P-Q)*(t-P))))
g = S.factor(S.cancel(5*P*t*d*H**2*g4/((P-Q)*(t-P)*(Q-t)*(Q-1))))
assert S.Poly(f,Q,t,R,P).degree(Q) == 1
assert S.Poly(g,Q,t,R,P).degree(Q) == 2
a, b = S.Poly(f,Q).all_coeffs()
L = (-3*P+t+4)*R+3*P-4*t-1
associates(S.factor(S.resultant(f,g,Q)), P*t*H*L*Nw*Nd*a)
associates(S.factor(S.resultant(a,b,R)), P**3*t**3*d**4*(t+1-3*P)*H**4)

D0 = t*t-4*t+1
A2 = 2*R*t**4-12*R*t**3+21*R*t**2-R*t+t**3-21*t**2+12*t-2
B2 = R*t**4-4*R*t**3-5*R*t**2+5*t**3+4*t*t-t
associates(S.factor(f.subs(P,(t+1)/3)), (R-t)*(Q*A2+B2))
associates(S.factor(S.resultant(A2,B2,R)), t*t*d*(t+1)**2*D0)
zero(H.subs(P,(t+1)/3)-D0)
zero(Nd.subs({P:(t+1)/3,R:t}))

D1 = t+4-3*P
D2 = 4*t+1-3*P
B1 = t+1-3*P
RR, WW, DD, OO = D2/D1, (t+1)/D1, B1/(D1*D2), t/D2
zero(WR.subs(R,RR)-WW)
zero(DR.subs(R,RR)-DD)
zero(OR.subs(R,RR)-OO)
associates(S.factor(f.subs(R,RR)), Q*d*d*B1*H**2/D1**2)
_, _, T2, H2, Z0, B = polys(t, RR, P, WW, DD, OO, False)
zero(T2.subs(Q,0)-12*(t-P)*d/D1)
zero((Z0+2*B*H2*(Q-1)*(Q-t)/T2).subs(Q,0)-B1/(2*D1))
print("regular: exact projection, full leader loss, and false unit score", flush=True)

# H = 0. W remains an actual independent nonzero marked score.
tt = P*(3*P-4)/(2*(2*P-3))
dd = tt-1
RR = S.factor(-(P-tt)*(2*tt-1)/(tt*(tt-2)*e))
OO = S.factor((W*e-RR*dd)*tt/(2*RR*(2*tt-1)*(P-tt)))
DD = S.factor((W-1-(RR-1)*e/dd
               -2*(RR/tt-1)*OO*e*(P-tt)/dd)/(2*e*(P-tt)))
Ls = (P-2)*(3*P-4)*W+P*P-2
Ns = 6*P**3*W-33*P**2*W+3*P**2+58*P*W-12*P-32*W+10
Bs = 3*P*P-6*P+2
N1 = 3*P*P-8*P+6
zero(DD+(2*P-3)*Ns/(6*(P-2)**2*e**2))
zero(H.subs(t,tt))
zero(Nw.subs({t:tt,R:RR}, simultaneous=True))
g3, g4, *_ = polys(tt, RR, P, W, DD, OO)
fac = P*(P-2)**3*e**2*(3*P-4)**2
f = S.factor(S.cancel(fac*g3/((P-Q)*N1)))
g = S.factor(S.cancel(5*(2*P-3)*fac*g4/((P-Q)*(Q-tt)*(Q-1)*N1)))
assert S.Poly(f,Q,P,W).degree(Q) == 1
assert S.Poly(g,Q,P,W).degree(Q) == 2
a,b = S.Poly(f,Q).all_coeffs()
associates(S.factor(S.resultant(f,g,Q)),
           P*W*(P-2)**3*e**2*(3*P-4)*Ls*Ns*a)
associates(S.factor(S.resultant(a,b,W)),
           P**2*(P-2)**8*e**4*(3*P-4)**3*Bs)
associates(S.rem(a,Bs,P), W*((12*P-19)*W-5*P+8))
zero(Ns.subs(W,P)-e*(2*P-5)*Bs)
zero(Bs.subs(P,S.Rational(19,12))-S.Rational(1,48))
WW = (2-P*P)/((P-2)*(3*P-4))
associates(S.factor(f.subs(W,WW)), Q*(P-2)**2*e**2*Bs/(3*P-4))
zero(DD.subs(W,WW)-(2*P-3)*Bs/(3*(P-2)*e*(3*P-4)))
_, _, T2, H2, Z0, B = polys(tt,RR,P,WW,S.factor(DD.subs(W,WW)),S.factor(OO.subs(W,WW)),False)
zero(T2.subs(Q,0)-2*P*N1/((2*P-3)*(3*P-4)))
zero((Z0+2*B*H2*(Q-1)*(Q-tt)/T2).subs(Q,0)-Bs/(2*(P-2)*(3*P-4)))
print("singular: exact projection, full leader loss, and false unit score")
