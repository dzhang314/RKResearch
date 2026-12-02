"""Exact recorded case: live j=16, g16=0, assumed zero second retained mark."""

import sympy as S

P, t, Q, X = S.symbols("P t Q X")
d, e, k, ell = t-1, P-1, P-t, Q-1
H = 3*P**2-10*P+9
half = S.Rational(1, 2)
R = S.Rational


def zero(value):
    assert S.cancel(value) == 0


om, source, W = -(5*P-9)/(2*H), -e/(d*H), -2*k/(d*H)
a = om*e*k/d
zero(H-3*(P-R(5,3))**2-R(2,3))
zero(W-1+e/d-2*source*e*k+2*a)
zero(P*W-1+e/d-R(9,2)*source*e*k+3*a)
zero(W*e**2-2*source*e*k)
print("positive H, causal third-column values (no t division)", flush=True)

M, J = W/P, (t-P)/e
B, E = J-M*d/e, J-W*d/e
JP = 4*M*e*(P-half)
L = ell*(Q-t)
Z = 1-ell/d+2*((M-1)*om/e+source)*L
T1 = 2*Q*B-3*E
H1 = 1/d+om*(3*(W-1)-2*Q*(M-1))/e+source*(R(9,2)-2*Q)
T2 = -JP*d/e-2*B*ell**2
H2 = -ell/d+2*((M-1)*om/e+source)*ell**2-JP*om/e-2*source
I = -R(1,5)*(Q-t)*(Q-P)/((1-t)*(1-P)) \
    +(-a-W*P**3/5)*(Q-1)*(Q-t)/((P-1)*(P-t))
T4 = (J-W*P**2*d/e-2*B*Q**3/5)*L
H4 = I-(W*P**2-1)*om*L/e+Q**3*Z/5

xi = S.Symbol("xi")
at, ap = xi*L, om*L/e-d*xi*L/e
Wq = Z+2*B*L*xi
zero(-at+(M-1)*ap-Wq/2-(-half+ell/(2*d)-source*L))
zero(3*(-at+(W-1)*ap-Q*Wq/3-(-R(1,3)+ell/(3*d)-R(3,2)*source*L))
     +(T1*xi-H1)*L)
zero(JP*ap-Wq*ell**2+2*source*L-(T2*xi-H2)*L)
zero(-at+(W*P**2-1)*ap-Q**3*Wq/5-I-(T4*xi-H4))

a0 = 3*P**3-10*P**2+3*P+12
b0 = -P*(3*P-7)*(P-3)
f = a0*Q+b0
m = 3*a0*Q**2+(21*P**3-76*P**2+59*P+36)*Q-6*P**3+68*P**2-126*P
zero(T1*H2-H1*T2-3*(t-P)*(P-Q)*f/(P*d*H**2))
zero(T1*H4-H1*T4+(t-P)*(P-Q)*(t-Q)*(Q-1)*m/(5*P*d*H**2))
res = S.cancel(S.resultant(f,m,Q)/(4*P*(P-1)*(2*P-3)*(3*P-7)*H*a0))
assert abs(res) == 1
for p,value in ((0,12),(R(7,3),R(8,3)),(3,12)):
    zero(a0.subs(P,p)-value)
for p,q in ((R(7,3),0),(R(3,2),R(15,11))):
    zero(f.subs({P:p,Q:q}))
    assert a0.subs(P,p) != 0
print("two real rational fourth-detector candidates, degree guards retained", flush=True)

score = Z+2*B*L*H2/T2
unit = {P:R(7,3),Q:0}
normal = {P:R(3,2),Q:R(15,11)}
zero(T2.subs(unit)+4*(3*t-7)/3)
zero(score.subs(unit)-t/(2*d))
zero(T2.subs(normal)+1216*(2*t-3)/363)
Wq = 11*(11*t-15)/(57*d)
zero(score.subs(normal)-Wq)

p,q = normal[P],normal[Q]
spec = lambda z: S.factor(z.subs(normal))
wp, mp, ow, src = map(spec,(W,M,om,source))
mq = Wq/q
Ex, Lx = X-1, (X-1)*(X-t)
mat = S.Matrix([
    [d,p-1,q-1,0,ow*Lx],
    [-1,mp-1,mq-1,-half,-half+Ex/(2*d)-src*Lx],
    [-1,wp-1,Wq-1,-X/3,-R(1,3)+Ex/(3*d)-R(3,2)*src*Lx],
    [0,mp*(p-1)*(p-half),mq*(q-1)*(q-half),-Ex**2/4,-src*Lx/2],
    [-1,wp*p**2-1,Wq*q**2-1,-X**3/5,spec(I.subs(Q,X))],
])
zero(mat.det(method="domain-ge")
     -(t-X)*(X-1)*(2*X-3)*(11*X-15)**2*(2*t-3)*(11*t-15)/(282150*d**2))
print("false unit and exact nonzero fifth-detector determinant")
