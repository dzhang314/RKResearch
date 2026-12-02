"""Exact symbolic replay of the two physical-13 consistency determinants."""

import sympy as S

u, v, U, V, p = S.symbols("u v U V p")
d = v-u
delta = V-U
b = V/v-U/u
g = ((2*p*b-3*delta)*(V*d+delta*(p-u))
     + delta*(4*(V/v)*d*(v-u/2)-2*b*(p-u)**2))
linear = (U-V)*(u*U-v*V) - p*((U-V)**2+2*U*V*(u-v)**2/(u*v))
assert S.cancel(g-linear) == 0

# Normalize u=U=1. Factor each specialized rational coefficient before
# expanding the determinant to keep the independent exact replay short.
t, R, Q = S.symbols("t R Q")
d, ell = t-1, Q-1


def determinant(R, P, W, M, omega):
    Delta = R-1
    e = S.factor(P-1)
    J = S.factor((t-P)/e)
    B = S.factor(J+R/t-M*d/e)
    E = S.factor(J+R-W*d/e)
    Jt = S.factor(4*(R/t)*d*(t-S.Rational(1, 2)))
    Jp = S.factor(4*M*e*(P-S.Rational(1, 2)))
    T1 = 2*Q*B-3*E
    H1 = -Delta/d+omega*(3*(W-1)-2*Q*(M-1))/e
    T2 = Jt-Jp*d/e-2*B*ell**2
    H2 = R+Delta*ell/d+2*(M-1)*omega*ell**2/e-Jp*omega/e
    return S.factor(T1*H2-H1*T2)


F = t*t-4*t+1
zero_P = -t*(t+1)/F
zero_omega = F/(2*(t-2)*(2*t-1))
zero_W = determinant(S.Integer(-1), zero_P, S.Integer(0), S.Integer(0), zero_omega)
assert S.cancel(zero_W-3*(F*Q+t*(t+1))**2/(t*(t-2)*(2*t-1)**2)) == 0
print("zero marked stage14: exact square determinant", flush=True)

D = R**2*t+2*R*t**2-6*R*t+2*R+t
K = R**2*t+8*R*t**2-18*R*t+8*R+t
PN = t*(R-1)*(R*t-1)
PP = PN/D
assert S.cancel(2*PP*(R/t-1)-3*(R-1)+(R-1)*K/D) == 0
oo = D/K
rr = oo*(PP-1)*(PP-t)/d
ww = (R+1)*D/K
assert S.cancel(1+(R-1)*(PP-1)/d+2*(R/t-1)*rr-ww) == 0
scored_W = determinant(R, PP, ww, S.factor(ww/PP), oo)
expected = 6*(t-R)*(2*R*t-3*R+1)*(D*Q-PN)**2/(t*(R*t-1)*K**2)
assert S.cancel(scored_W-expected) == 0
assert S.factor(D.subs(R,t)) == 3*t*(t-1)**2
assert S.factor(K.subs(R,t)) == 9*t*(t-1)**2
print("nonzero marked stage14: exact factored determinant and 1/3 coefficient")
