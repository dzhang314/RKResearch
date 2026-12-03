"""Uncancelled new two-recipient determinant for the true second raw contact."""
from sympy import symbols,factor
A,B,S=symbols("A B S")
a,b,w=1-A,1-B,1-S
def eq(x,y=0):
    assert factor(x-y)==0,(x,y)
def J(t,c):
    return A*c*t/2-(A+c)*t*t/3+t**3/4
Mba=A*A*(3*S-2*A)/(6*B*(S-B))
Mwa=A*A*(2*A-3*B)/(6*S*(S-B))
Dp=A*A*((B+S)*A/3-B*S/2-A*A/4)
Db=B*(b-a)*(b-w)
Dw=S*(w-a)*(w-b)
eq(Dp-Db*Mba,-A*J(A,S))
eq(Dp-Dw*Mwa,-A*J(A,B))
eq(J(A,S)*J(S,B)-J(A,B)*J(S,S),-A*A*S*(A-S)**2*(B-S)/24)
print("actual b/w raw third corrections and complete nonzero two-recipient determinant")
print("no division by d3_a, epsilon12, eta_b, Mba or Mwa in the final determinant")
