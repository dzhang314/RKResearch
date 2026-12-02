"""Exact second-nearest co-clock exclusion under a silent omitted head."""

import sympy as S

t,R,Q,om0,src0,W0=S.symbols("t R Q omega source W")
r=S.Rational
P= r(3,2)
d,e,k,ell=t-1,P-1,P-t,Q-1
D=R*(2*t-3)*(4*t-3)+t
NS=2*R**2*t**2-3*R**2*t-8*R*t**2+16*R*t-6*R-t
NW=2*R**2*t**3-9*R**2*t**2+9*R**2*t-23*R*t**3+82*R*t**2-90*R*t+27*R-4*t**2+6*t


def zero(x):
    assert S.cancel(x)==0


def assoc(x,y):
    a,b = (S.Poly(z,R,t,domain=S.QQ) for z in (x,y))
    assert not a.is_zero and not b.is_zero
    assert a == b.mul_ground(a.LC()/b.LC())


a0=om0*e*k/d
E=(
 W0-1-(R-1)*e/d-2*src0*e*k-2*(R/t-1)*a0,
 P*W0-1-(t*R-1)*e/d-r(9,2)*src0*e*k-3*(R-1)*a0,
 W0*e**2-R*d*e-4*(R/t)*d*(t-r(1,2))*a0-2*src0*e*k,
)
A,b=S.linear_eq_to_matrix(E,(om0,src0,W0))
zero(A.det()+3*(2*t-3)**2*D/(64*t*d))
AS=A.copy()
AS[:,1]=b
zero(AS.det()+(2*t-3)**2*NS/(32*t*d**2))
zero(NS.subs(R,-t/((2*t-3)*(4*t-3)))-9*t*d**2/((2*t-3)*(4*t-3)**2))
om,src,W=t*(2*R*t-3*R+1)/D,2*NS/(3*d*D),-2*NW/(3*d*D)
for row in E:
    zero(row.subs({om0:om,src0:src,W0:W}))
print("exact singular S Cramer guard and all three measured rows",flush=True)

a=om*e*k/d
M,J=W/P,(t-P)/e
B,Eb=J+R/t-M*d/e,J+R-W*d/e
Jt,Jp=4*(R/t)*d*(t-r(1,2)),4*M*e*(P-r(1,2))
L=ell*(Q-t)
Z=1+(R-1)*ell/d+2*((M-1)*om/e+src)*L
T1,H1=2*Q*B-3*Eb,-(R-1)/d+om*(3*(W-1)-2*Q*(M-1))/e+src*(r(9,2)-2*Q)
T2,H2=Jt-Jp*d/e-2*B*ell**2,R+(R-1)*ell/d+2*((M-1)*om/e+src)*ell**2-Jp*om/e-2*src
I=-r(1,5)*(Q-t)*(Q-P)/((1-t)*(1-P)) \
  -R*t**3/5*(Q-1)*(Q-P)/((t-1)*(t-P)) \
  +((R*t*t-1)*a-W*P**3/5)*(Q-1)*(Q-t)/((P-1)*(P-t))
T4=(J+R*t*t-W*P*P*d/e-2*B*Q**3/5)*L
H4=I-(W*P*P-1)*om*L/e+Q**3*Z/5
f=S.cancel(3*t*d*D**2*S.factor(T1*H2-H1*T2)/((2*Q-3)*(2*t-3)))
m=S.cancel(-45*t*d*D**2*S.factor(T1*H4-H1*T4)/((t-Q)*(Q-1)*(2*Q-3)*(2*t-3)))
assert S.Poly(f,Q,t,R).degree(Q)==1
assert S.Poly(m,Q,t,R).degree(Q)==2
lead,const=S.Poly(f,Q).all_coeffs()
K=(4*t*t-9)*R**2-(22*t*t-41*t+9)*R-5*t
mf = S.Poly(m,Q).all_coeffs()
assoc(mf[0]*const**2-mf[1]*const*lead+mf[2]*lead**2,
      R*t*d**2*D**2*NS*K*lead)
print('first linear-versus-quadratic resultant',flush=True)
assoc(S.resultant(lead,const,R),t**11*d**16*(2*t-7)*(2*t-3)**8)
assoc(S.gcd(lead.subs(t,r(7,2)),const.subs(t,r(7,2))),2*R-7)
zero(src.subs({t:r(7,2),R:r(7,2)}))
zero(S.prem(const,K,R))
zero(K.subs(t,-r(3,2))+15*(16*R-1)/2)
zero(f.subs({t:-r(3,2),R:r(1,16)})-r(84375,16384)*Q)
print("padded fourth resultant and both genuine leading exceptions",flush=True)

V=S.factor((Z*T2+2*B*L*H2).subs(Q,0))
N=S.cancel(9*d*D**2*V)
S.Poly(N,R,t)
assoc(S.resultant(N,K,R),t**3*d**8*(2*t-7)*(2*t-3)**6)
assoc(K.subs(t,r(7,2)),(2*R-7)*(8*R+1))
zero(V.subs({t:r(7,2),R:-r(1,8)})+r(261,40))
print("original unit-score determinant cannot vanish",flush=True)
