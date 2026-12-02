"""Exact co-clock silent-omission source gate, including unscored third."""

import sympy as S

P,R,Q,X,om0,src0,W0 = S.symbols("P R Q X omega source W")
r = S.Rational
t,half = r(3,2),r(1,2)
d,e,k,ell = t-1,P-1,P-t,Q-1
H = 3*P**2-10*P+9


def zero(x):
    assert S.cancel(x) == 0


def assoc(x,y):
    c=S.cancel(x/y)
    assert c.is_Rational and c!=0


a0=om0*e*k/d
cols=(
 W0-1-(R-1)*e/d-2*src0*e*k-2*(R/t-1)*a0,
 P*W0-1-(t*R-1)*e/d-r(9,2)*src0*e*k-3*(R-1)*a0,
 W0*e**2-R*d*e-4*(R/t)*d*(t-half)*a0-2*src0*e*k,
)
A,_=S.linear_eq_to_matrix(cols,(om0,src0,W0))
zero(A.det()+e**2*(2*P-3)**2*H/2)
zero(H-3*(P-r(5,3))**2-r(2,3))
NS = 6*P*R**2-10*P*R+6*P-9*R**2+15*R-6
NW = 3*P*R-8*P-3*R+12
om,src,W = (6*P*R-10*P-9*R+18)/(4*H),-NS/(3*H),NW/(2*H)
for row in cols:
    zero(row.subs({om0:om,src0:src,W0:W}))
print("positive determinant scale, all exact third reads",flush=True)

a=om*e*k/d
M,J=W/P,(t-P)/e
B,E=J+R/t-M*d/e,J+R-W*d/e
Jt,Jp=4*(R/t)*d*(t-half),4*M*e*(P-half)
L=ell*(Q-t)
Z=1+(R-1)*ell/d+2*((M-1)*om/e+src)*L
T1=2*Q*B-3*E
H1=-(R-1)/d+om*(3*(W-1)-2*Q*(M-1))/e+src*(r(9,2)-2*Q)
T2=Jt-Jp*d/e-2*B*ell**2
H2=R+(R-1)*ell/d+2*((M-1)*om/e+src)*ell**2-Jp*om/e-2*src
I=-r(1,5)*(Q-t)*(Q-P)/((1-t)*(1-P)) \
  -R*t**3/5*(Q-1)*(Q-P)/((t-1)*(t-P)) \
  +((R*t**2-1)*a-W*P**3/5)*(Q-1)*(Q-t)/((P-1)*(P-t))
T4=(J+R*t**2-W*P**2*d/e-2*B*Q**3/5)*L
H4=I-(W*P**2-1)*om*L/e+Q**3*Z/5
f=S.cancel(-4*P*H**2*(T1*H2-H1*T2)/((P-Q)*(2*P-3)))
m=S.cancel(-120*P*H**2*(T1*H4-H1*T4)/((P-Q)*(2*P-3)*(Q-1)*(2*Q-3)))
assert S.Poly(f,Q,P,R).degree(Q)==1
assert S.Poly(m,Q,P,R).degree(Q)==2
lead,const=S.Poly(f,Q).all_coeffs()
LC=6*P*R-6*P-11*R+14
assoc(S.resultant(f,m,Q),P*H*NW*LC*NS*lead)
assoc(S.resultant(lead,const,R),P**3*(6*P-5)*H**4)
zero(lead.subs(P,r(5,6))-(2*R-3)*(123*R-223)/6)
zero(const.subs(P,r(5,6))+5*(2*R-3)*(21*R-26)/4)
assert 223*21 != 26*123
zero(NS.subs({P:r(5,6),R:r(3,2)}))
print("padded resultants and exact leader loss",flush=True)

rl=(6*P-14)/(6*P-11)
zero(LC.subs(P,r(11,6))-3)
zero(f.subs(R,rl)-8*Q*(6*P-5)*H**2/(6*P-11)**2)
zero(src.subs(R,rl)+4*(6*P-5)/(3*(6*P-11)**2))
score=Z+2*B*L*H2/T2
vl={R:rl,Q:0}
zero(T2.subs(vl)-6*(2*P-3)/(6*P-11))
zero(score.subs(vl)-(6*P-5)/(2*(6*P-11)))

rw=(8*P-12)/(3*(P-1))
q=r(15,11)
zero(f.subs(R,rw)-4*P*(11*Q-15)*H**2/(3*(P-1)**2))
vw={R:rw,Q:q}
zero(T2.subs(vw)-608*(2*P-3)/(363*(P-1)))
Wq=11*(11*P-15)/(57*(P-1))
zero(score.subs(vw)-Wq)
Mt,Mq=rw/t,Wq/q
sr,oo=(S.factor(z.subs(R,rw)) for z in (src,om))
Ex,Lx=X-1,(X-1)*(X-t)
mat=S.Matrix([
 [d,e,q-1,0,oo*Lx],
 [Mt-1,-1,Mq-1,-half,-half-(rw-1)*Ex/(2*d)-sr*Lx],
 [rw-1,-1,Wq-1,-X/3,-r(1,3)-(t*rw-1)*Ex/(3*d)-t*sr*Lx],
 [Mt*d*(t-half),0,Mq*(q-1)*(q-half),-Ex**2/4,-rw*d*Ex/4-sr*Lx/2],
 [rw*t*t-1,-1,Wq*q*q-1,-X**3/5,I.subs({R:rw,Q:X})],
])
zero(mat.det(method="domain-ge")
     +(P-X)*(2*P-3)*(11*P-15)*(X-1)*(2*X-3)*(11*X-15)**2/(282150*(P-1)**2))
print("invalid unit and independent fifth-detector determinant",flush=True)
