"""Exact no-adjacent-tap guard in the genuine silent-sixteen chart."""

import sympy as S

P,t,Q,o,s,W=S.symbols("P t Q omega source W")
h=S.Rational(1,2)
q=S.Rational
d,e,k,l=t-1,P-1,P-t,Q-1
R=1/(3-2*t)
a=o*e*k/d


def zero(x):
    assert S.cancel(x)==0


E=(
 W-1-(R-1)*e/d-2*s*e*k-2*(R/t-1)*a,
 P*W-1-(t*R-1)*e/d-q(9,2)*s*e*k-3*(R-1)*a,
 W*e**2-R*d*e-4*(R/t)*d*(t-h)*a-2*s*e*k,
)
A,b=S.linear_eq_to_matrix(E,(o,s,W))
zero(A.det()+3*P*(t-P)**2*(P-2)*e**2/t)
C=A.copy()
C[:,1]=b
zero(C.det()+6*(t-P)**3*e**2/(t*(2*t-3)**2))
meas={
 o:-t*(2*P-3)/(2*P*(P-2)*(2*t-3)),
 s:2*(t-P)/(P*(P-2)*(2*t-3)**2),
 W:-(P*t-3*P+t)/(P*(P-2)*(2*t-3)),
}
for row in E:
    zero(row.subs(meas))
print("literal third pencil, independent nonzero Cramer numerator",flush=True)

M,J=W/P,(t-P)/e
B,Ed=J+R/t-M*d/e,J+R-W*d/e
Jt,Jp=4*(R/t)*d*(t-h),4*M*e*(P-h)
L=l*(Q-t)
Z=1+(R-1)*l/d+2*((M-1)*o/e+s)*L
T1,H1=2*Q*B-3*Ed,-(R-1)/d+o*(3*(W-1)-2*Q*(M-1))/e+s*(q(9,2)-2*Q)
T2,H2=Jt-Jp*d/e-2*B*l*l,R+(R-1)*l/d+2*((M-1)*o/e+s)*l*l-Jp*o/e-2*s
I=-q(1,5)*(Q-t)*(Q-P)/((1-t)*(1-P)) \
  - R*t**3/5*(Q-1)*(Q-P)/((t-1)*(t-P)) \
  +((R*t*t-1)*a-W*P**3/5)*(Q-1)*(Q-t)/((P-1)*(P-t))
T4=(J+R*t*t-W*P*P*d/e-2*B*Q**3/5)*L
H4=I-(W*P*P-1)*o*L/e+Q**3*Z/5
V=2*P**2-4*P+3*t
D=P**2*t*(P-2)**2*(2*t-3)**2
f=-V*Q+P*t*(2*P-1)
m=-V*Q**2+(2*P**2*t-4*P**2-5*P*t+8*P-4*t)*Q+8*P**2*t-4*P*t
zero((T1*H2-H1*T2).subs(meas)+3*(t-P)*(P-Q)*d*f/D)
zero((T1*H4-H1*T4).subs(meas)-3*(t-P)*(P-Q)*(t-Q)*(Q-1)*d*m/(5*D))
rr=S.cancel(S.resultant(f,m,Q)/(P*t*(t-P)*(P-2)*(2*P-1)*V))
assert rr.is_Rational and rr!=0
zero(V.subs(P,h)-3*(t-h))
print("both original fourth determinants and padded resultant",flush=True)

unit={P:h,Q:0}
zero((Z*T2+2*B*L*H2).subs(meas).subs(unit)+2*d*(2*t-1)**2/(2*t-3)**2)
print("actual cubic unit-score obstruction")
