"""Exact coefficient cancellation for the true common-z condition."""
from sympy import symbols,expand,cancel
X,a,b,w,z,A,B,m0,m1,e,J0,J1,J2,F0,F1=symbols("X a b w z A B m0 m1 e J0 J1 J2 F0 F1")
chi=A*(m1-a*m0)/(B*(m1-b*m0))
p=(chi*(X-b)/A-(X-a)/B)/(a-b)
assert cancel(p-(m1-m0*X)/(B*(m1-b*m0)))==0
G=(J2-z*J1)*F0-(J1-z*J0)*F1
assert expand(G-(J2*F0-J1*F1-z*(J1*F0-J0*F1)))==0
print("exact rational: true common-z actuator difference reduces to its original affine polynomial")
