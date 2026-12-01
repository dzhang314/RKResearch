"""Replay the symbolic numerator and fourth-contact transfer identities."""
from sympy import cancel,expand,symbols
k,a,B,L,F,R,q,theta,q1,f,r=symbols("k a B L F R q theta q1 f r")
C,h,E,D0,p0=symbols("C h E D0 p0")
M=C*(E*B-F*D0)*B+(-D0-h*B)*(p0*B-q*D0)
Q=k*B**2-L*(F+R)*B+L**2*q
assert expand(M.subs({E:C*k-h*F,D0:C*L-h*B,p0:C*R-h*q})-C**2*Q)==0
assert expand(k*Q-(k*B-F*L)**2-L*(B*(k*(F-R))+L*(k*q-F*F)))==0
assert expand(L*(B*a*L-L*a*B))==0
print("Exact divided-difference reduction and denominator-free square.")

A=1-f
B=(F*F-k*q)/A
L=k*(F-R)/A
K1=(q*(F-R)+q1*B)/(1+r)
D=(k*q+q1*L-R*R)/(1+r)
P=F*R-k*q
Fstar=F+theta*q
Bstar=B+theta*K1
lstar=L+theta*(D+Bstar)
kstar=k+theta*(F+R)+theta**2*q
expected=P*((k+theta*F)*(1+r+theta*q1)/A+theta*(R+theta*q))/(1+r)
assert cancel(kstar*Bstar-Fstar*lstar-expected)==0
assert cancel((theta*f*(1+r+theta*q1)/A+theta*(r+theta*q1))/(1+r)-
              theta*(f+r+theta*q1)/(A*(1+r)))==0
assert cancel((k+2*theta*F+theta**2*F**2/k)-(k+theta*F)**2/k)==0
print("Exact contact transfer, no division by a new mark or height pivot.")
