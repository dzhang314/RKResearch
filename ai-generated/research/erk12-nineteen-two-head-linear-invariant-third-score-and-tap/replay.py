"""Exact stationary and quiet invariant-eighth tail eliminations."""

import sympy as S

P, t, y, X = S.symbols("P t y X")
d, e, k = t-1, P-1, P-t
l = y-1
j = (t-P)/e
half = S.Rational(1, 2)


def coefficients(R, W, M, delta, omega):
    D = R-1
    B = S.factor(j+R/t-M*d/e)
    E = S.factor(j+R-W*d/e)
    Jt = 4*(R/t)*d*(t-half)
    Jp = 4*M*e*(P-half)
    Z0 = 1+D*l/d+2*(delta+(M-1)*omega/e)*l*(y-t)
    T1 = 2*y*B-3*E
    H1 = -D/d+delta*(3-2*y)+omega*(3*(W-1)-2*y*(M-1))/e
    T2 = Jt-Jp*d/e-2*B*l**2
    H2 = R+D*l/d+2*(delta+(M-1)*omega/e)*l**2-Jp*omega/e
    a_tP = omega*e*k/d
    a_uP = (R+delta*k)*e-a_tP
    v_u = -S.Rational(1, 5)
    v_t = R*d-R*t**3/5
    v_P = a_uP+R*t*t*a_tP-W*P**3/5
    F = (v_u*(y-t)*(y-P)/((1-t)*(1-P))
         + v_t*(y-1)*(y-P)/((t-1)*(t-P))
         + v_P*(y-1)*(y-t)/((P-1)*(P-t)))
    T4 = (j+R*t*t-W*P*P*d/e-2*B*y**3/5)*l*(y-t)
    H4 = F-(R+(delta+(W*P*P-1)*omega/e)*(y-t))*l+y**3*Z0/5
    return T1, H1, T2, H2, T4, H4, Z0, B, F


G = (3-2*t)*P-4+3*t
R, W = e/G, d/G
delta = S.factor((W-1-(R-1)*e/d)/(2*e*k))
T1, H1, T2, H2, T4, H4, _, _, _ = coefficients(R, W, W/P, delta, S.Integer(0))
G3 = S.factor(T1*H2-H1*T2)
G4 = S.factor(T1*H4-H1*T4)
assert S.cancel(G3+6*(t-P)*(P-y)*d*(P*t-(P+t-1)*y)/(P*t*G**2)) == 0
assert S.cancel(S.factor(G4.subs(y,P*t/(P+t-1)))
                +8*P*t*(t-P)*e**3*d**4/(5*(P+t-1)**4*G**2)) == 0
print("stationary: first marked determinant and nonzero specialization", flush=True)

D = t*t-4*t+1
E = 5*t*t-14*t+5
R = -(P-t)*(2*t-1)/(t*(t-2)*e)
omega = -t*d/(2*(2*t-1)*(P-t))
delta = (P*D+t*(t+1))/(2*(t-P)*e*(t-2)*(2*t-1))
assert S.cancel(1+(R-1)*e/d+2*delta*e*k+2*(R/t-1)*omega*e*k/d) == 0
T1, H1, T2, H2, _, _, Z0, B, F = coefficients(
    R, S.Integer(0), S.Integer(0), delta, omega)
G3 = S.factor(T1*H2-H1*T2)
assert S.cancel(G3+3*(t-P)*(P-y)*d*(D*y+t*(t+1))/(t**2*e**2*(t-2)**2)) == 0
Q = -t*(t+1)/D
t1, h1 = S.factor(T1.subs(y,Q)), S.factor(H1.subs(y,Q))
assert S.cancel(t1+(t-P)*d*(t+1)*E/(t*e*(t-2)*D)) == 0
assert S.cancel(h1+(t+1)*(-4*P*t+2*P+5*t*t-3*t)/(2*t*e*(t-2)*(2*t-1))) == 0
assert S.cancel(t*(5*t-3)/(2*(2*t-1))-Q-t*d*E/(2*(2*t-1)*D)) == 0
Z = D*(P*D+t*(t+1))/(t*e*(t-2)*E)
assert S.cancel(Z0.subs(y,Q)+2*B*h1*(Q-1)*(Q-t)/t1-Z) == 0

r1 = -S.Rational(1, 2)+(R-(R-1)/(2*d))*(X-1)
z = X-1
m = S.Matrix([
    [1, 1, 1, 1, 0, (R+delta*(X-t))*z],
    [0, d, e, Q-1, 0, omega*z*(X-t)],
    [1, R/t, 0, Z/Q, -half, r1],
    [1, R, 0, Z, -X/3, 2*r1/3],
    [0, R/t*d*(t-half), 0, Z/Q*(Q-1)*(Q-half), -z*z/4, -R*d*z/4],
    [1, R*t*t, 0, Z*Q*Q, -X**3/5, F.subs(y,X)],
]).applyfunc(S.factor)
det = S.factor(m.det(method="domain-ge"))
expected = ((t-P)*(P-X)*(t-X)*(X-1)*d**3*(2*t-1)*(P*D+t*(t+1))
            * (D*X+t*(t+1))**2 / (10*t**3*e**2*(t-2)**2*(t+1)*D*E))
assert S.cancel(det-expected) == 0
print("quiet: fourth clock and score, and distinct fifth detector contradiction")
