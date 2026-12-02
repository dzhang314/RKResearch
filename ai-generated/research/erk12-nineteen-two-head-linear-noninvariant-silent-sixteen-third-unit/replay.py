"""Exact causal unit-third gate for live omitted 16 with g16=0."""

import sympy as S

t, R, Q, X, om0, source0, WP = S.symbols("t R Q X omega source WP")
r = S.Rational
d, e, ell = t-1, S.Integer(-1), Q-1
L = ell*(Q-t)
Omega = 2*R*t-3*R+1
D = -9*Omega
H = -2*R**2*t**2+9*R**2*t-9*R**2-7*R*t**2+11*R*t-2*t


def zero(x):
    assert S.cancel(x) == 0


def assoc(x,y):
    c = S.cancel(x/y)
    assert c.is_Rational and c != 0


E = (
    WP-1+(R-1)/d-2*source0*t-2*(R/t-1)*om0*t/d,
    -1+(t*R-1)/d-r(9,2)*source0*t-3*(R-1)*om0*t/d,
    WP+R*d-4*R*(t-r(1,2))*om0-2*source0*t,
)
A,b = S.linear_eq_to_matrix(E,(om0,source0,WP))
zero(A.det()-t**2*D/d)
AS = A.copy()
AS[:,1] = b
zero(AS.det()+t**2*(R-1)*(R*t-1)/d**2)
om, src = (-9*R*t+18*R-9)/(2*D), -(R-1)*(R*t-1)/(d*D)
for row in E:
    zero(row.subs({om0:om,source0:src,WP:H/(d*D)}))
print("original third unit: nonzero determinant and exact forced polynomial", flush=True)

J = -t
B,E0 = J+R/t,J+R
Jt = 4*(R/t)*d*(t-r(1,2))
Z = 1+(R-1)*ell/d+2*(src-om/e)*L
T1 = 2*Q*B-3*E0
H1 = -(R-1)/d+om*(-3+2*Q)/e+src*(r(9,2)-2*Q)
T2 = Jt-2*B*ell**2
H2 = R+(R-1)*ell/d+2*(src-om/e)*ell**2-2*src
I = -r(1,5)*(Q-t)*Q/(1-t) \
    - R*t**3/5*(Q-1)*Q/(d*t) \
    +((R*t**2-1)*om*t/d)*(Q-1)*(Q-t)/t
T4 = (J+R*t**2-2*B*Q**3/5)*L
H4 = I+om*L/e+Q**3*Z/5
G3,G4 = T1*H2-H1*T2,T1*H4-H1*T4
N3,N4 = S.cancel(9*t*d*Omega*G3),S.cancel(45*t*d*Omega*G4)
S.Poly(N3,Q,t,R)
S.Poly(N4,Q,t,R)

leadguard = (t-3)**2*(2*t-3)
f = S.cancel(leadguard*S.rem(N3,H,R)/(27*Q*d**2))
m = S.cancel(-leadguard*S.rem(N4,H,R)/(9*Q*(t-Q)*(Q-1)*d**2))
assert S.Poly(f,Q,t,R).degree(Q) == 1
assert S.Poly(m,Q,t,R).degree(Q) == 2
a0,b0 = S.Poly(f,Q).all_coeffs()
V = (R**2*(14*t**6-38*t**5+43*t**3+39*t**2-87*t+27)
     +R*(4*t**5+17*t**4-73*t**3+59*t**2-3*t)+6*t**3-8*t**2)
C = 4*t**3-23*t**2+28*t-12
assoc(S.resultant(f,m,Q),t*(t-3)*(2*t-3)*a0*V)
assoc(S.resultant(a0,H,R),t*(t-3)**2*d**2*(2*t-3)*C)
assoc(S.resultant(a0,b0,R),t**2*(t-3)**2*(t-2)*d*(2*t-3))
assoc(S.resultant(V,H,R),t**2*(t-3)**3*d**4*(t+1)**2*(2*t-3)**2)
zero(C.subs(t,2)+16)
print("both original projections and exact finite-leader guards", flush=True)

zero(H.subs(t,-1)+2*(10*R-1)*(R+1))
zero(H.subs(t,3)+6*(5*R+1))
zero(H.subs(t,r(3,2))-3*(R-4)/4)
for tt,rr,gcd in ((-1,r(1,10),Q),(3,-r(1,5),Q),(r(3,2),4,Q*(11*Q-15))):
    pair = {t:tt,R:rr}
    assert Omega.subs(pair) != 0
    a,b = [S.fraction(S.cancel(x.subs(pair)))[0] for x in (G3,G4)]
    assoc(S.gcd(a,b),gcd)
print("all three original fibres, including the two linear losses", flush=True)

tt,rr,q=r(3,2),S.Integer(4),r(15,11)
data = {t:tt,R:rr,Q:q}
spec = lambda z:S.factor(z.subs(data,simultaneous=True))
zero(spec(T2)-r(608,121))
zero(spec(H2)-r(32,121))
Wq=spec(Z+2*B*L*H2/T2)
zero(Wq-r(55,19))
ds, Mt, Mq, srcs = tt-1,rr/tt,Wq/q,spec(src)
Ex,Lx = X-1,(X-1)*(X-tt)
mat = S.Matrix([
    [ds,e,q-1,0,spec(om)*Lx],
    [Mt-1,-1,Mq-1,-r(1,2),-r(1,2)-(rr-1)*Ex/(2*ds)-srcs*Lx],
    [rr-1,-1,Wq-1,-X/3,-r(1,3)-(tt*rr-1)*Ex/(3*ds)-r(3,2)*srcs*Lx],
    [Mt*ds*(tt-r(1,2)),0,Mq*(q-1)*(q-r(1,2)),-Ex**2/4,-rr*ds*Ex/4-srcs*Lx/2],
    [rr*tt**2-1,-1,Wq*q**2-1,-X**3/5,spec(I.subs(Q,X))],
])
zero(mat.det(method="domain-ge")-X*(X-1)*(2*X-3)*(11*X-15)**2/6270)
print("last genuine fifth-detector determinant is nonzero")
