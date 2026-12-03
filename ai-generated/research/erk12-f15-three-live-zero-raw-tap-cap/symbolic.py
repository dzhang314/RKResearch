"""Exact scalar receipts for the zero earliest raw tap."""
from sympy import Rational as Q, S, diff, factor, symbols

def eq(x,y=0):
    assert factor(x-y)==0,(x,y)

A,B,S0,v0,v1,K0,K1,la,lw,s0,s1= symbols("A B S v0 v1 K0 K1 la lw s0 s1")
eq((v0*K1-v1*K0).subs({K0:(S0-A)*v0,K1:(S0-B)*v1}),
   (A-B)*v0*v1)
print("literal v,K determinant on a,b is (b-a)*v_a*v_b")

e12,p8,I3,I4,Q0,alpha=symbols("epsilon12 p8 I3 I4 Q0 alpha")
# U3=-I3/3 denotes the corrected scalar cubic moment before inserting the
# independent quadrature error -epsilon12 from T^3 K9.
eq((I4/4-I3/9)-(-I3+e12)/9,I4/4-e12/9)
eq(-(I3-e12)/3,13*e12/27+(-I3-4*e12/9)/3)
eq(-p8*e12/9-p8*e12/4,-13*p8*e12/36)
eq(-(I4+e12)/4, -13*e12/36-(I4-4*e12/9)/4)
print("no-tap reflected quotients: I(T^4 P*)=4 epsilon12/9, Q=13 epsilon12/27, d3(v)=-13 epsilon12/36")

X,e,z,h,c,d=symbols("X e z h c d")
def F(p,j):
    return (sum(p[:j+1])-(j+1)*p[j+1])/S((j+1)*(j+2))
r=[c]*5
p=[r[j+1]-e*r[j] for j in range(4)]
n=[p[j+1]-z*p[j] for j in range(3)]
for j in range(2):
    eq(F(n,j))
eq(diff((1-X)**3/3,X),-(1-X)**2)
k=[h**j*d for j in range(5)]
eq((k[0]-k[1])/3,(1-h)*d/3)
eq(F([S(0),c,(3*z-1)*c],0),-c/2)
print("zero zeta uses the physical h frequency and positive T^2 X Gram; -1/4 leaves nonzero first reflected primitive")
