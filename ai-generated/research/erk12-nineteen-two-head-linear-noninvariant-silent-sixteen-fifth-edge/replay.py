"""Exact no-stationary-head test for the silent stage-sixteen source."""

import sympy as S

P,t,Q,X,R,src,W=S.symbols("P t Q X R source W")
r=S.Rational
d,e,k,ell=t-1,P-1,P-t,Q-1
D=4*P*t-9*P-9*t+18


def zero(z):
    assert S.cancel(z)==0


E0=(
 W-1-(R-1)*e/d-2*src*e*k,
 P*W-1-(t*R-1)*e/d-r(9,2)*src*e*k,
 W*e**2-R*d*e-2*src*e*k,
)
A,b=S.linear_eq_to_matrix(E0,(R,src,W))
zero(A.det()+k**2*e**2*D/(2*d))
B0=A.copy()
B0[:,1]=b
zero(B0.det()+k**2*e**2/d)
vals={R:-(5*P-9)/D,src:2/D,W:-(5*t-9)/D}
for z in E0: zero(z.subs(vals))
print("paid third pencil and actual nonzero Cramer numerator",flush=True)

M,J=W/P,(t-P)/e
B,E=J+R/t-M*d/e,J+R-W*d/e
Jt,Jp=4*(R/t)*d*(t-r(1,2)),4*M*e*(P-r(1,2))
L=ell*(Q-t)
Z=1+(R-1)*ell/d+2*src*L
T1,H1=2*Q*B-3*E,-(R-1)/d+src*(r(9,2)-2*Q)
T2,H2=Jt-Jp*d/e-2*B*ell**2,R+(R-1)*ell/d+2*src*ell**2-2*src
I=-r(1,5)*(Q-t)*(Q-P)/((1-t)*(1-P)) \
   -R*t**3/5*(Q-1)*(Q-P)/((t-1)*(t-P)) \
   -W*P**3/5*(Q-1)*(Q-t)/((P-1)*(P-t))
T4,H4=(J+R*t*t-W*P*P*d/e-2*B*Q**3/5)*L,I+Q**3*Z/5
p=4*P*t-15*P-15*t+27
f=p*Q+6*P*t
m=p*Q**2+(6*P*t-30*P-30*t+54)*Q+24*P*t
spec=lambda z:S.factor(z.subs(vals))
zero(spec(T1*H2-H1*T2)+6*(t-P)*(P-Q)*d*f/(P*t*D**2))
zero(spec(T1*H4-H1*T4)-6*(t-P)*(P-Q)*(t-Q)*(Q-1)*d*m/(5*P*t*D**2))
mu=S.cancel(S.resultant(f,m,Q)/(12*P*t*p*(p+4*P*t)))
assert abs(mu)==1
print("paid fourth consistency and forced coincident fourth clock",flush=True)

tr,qr=(15*P-27)/(8*P-15),r(3,2)
at=lambda z:S.factor(spec(z).subs({t:tr,Q:qr},simultaneous=True))
zero((15*P-27).subs(P,r(15,8))-r(9,8))
zero(at(T1)+8*(4*P-9)*(7*P-12)/(3*(2*P-3)*(8*P-15)))
zero(at(H1)+2*(8*P-15)/(3*(2*P-3)))
zero(at(T2)-14*(4*P-9)*(7*P-12)/(3*(2*P-3)*(8*P-15)))
wq=(26*P**2-90*P+81)/(3*(2*P-3)**2)
zero(at(Z+2*B*L*H2/T2)-wq)
rt,ss,wp=(at(z) for z in (R,src,W))
mt,mp,mq=rt/tr,wp/P,wq/qr
d0=tr-1
Ex,Lx=X-1,(X-1)*(X-tr)
mat=S.Matrix([
 [d0,e,qr-1,0,0],
 [mt-1,mp-1,mq-1,-r(1,2),-r(1,2)-(rt-1)*Ex/(2*d0)-ss*Lx],
 [rt-1,wp-1,wq-1,-X/3,-r(1,3)-(tr*rt-1)*Ex/(3*d0)-r(3,2)*ss*Lx],
 [mt*d0*(tr-r(1,2)),mp*e*(P-r(1,2)),mq*(qr-1)*(qr-r(1,2)),-Ex**2/4,-rt*d0*Ex/4-ss*Lx/2],
 [rt*tr*tr-1,wp*P*P-1,wq*qr*qr-1,-X**3/5,at(I.subs(Q,X))],
])
zero(mat.det(method="domain-ge")
     +(P-1)*(P-X)*(4*P-9)*(7*P-12)*(X-1)*(2*X-3)**2*(X-tr)/(180*(2*P-3)**3))
print("independent fifth-column determinant cannot vanish",flush=True)
