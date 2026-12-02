"""Independent exact arithmetic of the four paid monomial primitives."""

import sympy as S

Q,t,Z,a,psi,w,X=S.symbols("Q t Z a psi w X")
d=t-1
H=2*Q*t-4*Q-3*t+5
D=t*t-4*t+1


def zero(z):
    assert S.cancel(z)==0


E=[Z*Q**j-psi*t**j*Q*(Q-1)+(j+1)*a*t-(j+1)*w*t**j-Q*(t-Q)
   for j in range(1,5)]
A,b=S.linear_eq_to_matrix(E,(Z,a,psi,w))
zero(A.det()+Q**2*t**4*(Q-1)*(Q-t)**2*d*H)
AZ=A.copy()
AZ[:,0]=b
zero(AZ.det()+Q**2*t**4*(Q-1)*(Q-t)*d**4)

fit={
 Z:d**3/((Q-t)*H),
 a:-Q*(Q-1)*(Q-t)*d/(t*H),
 psi:-(Q-1)*(4*Q*t-2*Q-5*t*t+3*t)/(t*t*(Q-t)*H),
 w:Q*(Q-1)**2*d/(t*t*H),
}
for z in E:
    zero(z.subs(fit,simultaneous=True))
zero(fit[w]-fit[a]*fit[psi]
     -2*Q*(Q-1)**2*d*(Q*D+t*t+t)/(t**3*H*H))
print("literal column13 regularity and product compatibility",flush=True)

qr=-t*(t+1)/D
zero(D.subs(t,-1)-6)
zero(qr.subs(t,2)-2)
ps=- (2*t-1)/(t*t*(t-2))
zero(fit[psi].subs(Q,qr)-ps)
A=S.Matrix([[X**j,(j+1)*(t-ps*t**j),(j+1)**2*(t-ps*t**j),
             X*(t-X+(X-1)*ps*t**j)] for j in range(1,5)])
zero(A.det(method="domain-ge")
     +12*X*X*(t-X)*(X-1)*d**3*(D*(X-qr))**2/(t*(t-2)**3))
print("original physical12 augmented determinant and exact distinctness factors",flush=True)
