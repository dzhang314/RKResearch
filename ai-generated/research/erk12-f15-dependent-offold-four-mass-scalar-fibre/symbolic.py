"""Universal raw factor cancellations for the physical w-live ratio."""
from sympy import Symbol, symbols, factor, Rational as Q
A,B,S,Z,r= symbols("A B S Z r")
a,b,w,z=1-A,1-B,1-S,1-Z
def eq(f,g=0):
    assert factor(f-g)==0,(f,g)
sig=-B**2/(A*(3*B-2*A))
def j3(c):
    return A*B*c/2-(A+B)*c*c/3+c**3/4
def j4(c):
    return A*B*S*c/2-(A*B+A*S+B*S)*c*c/3+(A+B+S)*c**3/4-c**4/5
Ea=j3(A)+A*(A-B)*(a-w)/4
Eb=j3(B)+B*B*(A-B)*(b-w)/(4*(3*B-2*A))
eq(sig*Ea+Eb)
r0=sig*(b-z)/(a-z)
L0=A*(3*B-2*A)/(2*B*S)*(a-w)*(a-z)
L1=B/(2*S)*(b-w)*(b-z)
ldead=L0*r0+L1
gamma=(b*L0*r+a*L1)/(L0*r+L1)
eq(ldead,B*(b-z)*(b-a)/(2*S))
eq(gamma.subs(r,r0),w)
dead_eps=-18*S*B*(A-B)*ldead/(13*(3*B-2*A))
eq(-(b-z)*(sig*j4(A)+j4(B))+Q(13,180)*(A-3*B+5*S)*dead_eps)
print("universal Cstar proportional factor and exact dead-branch root of the mixed scalar numerator")

a,b,w,z,gamma,P6,e12,e13=symbols("a b w z gamma P6 epsilon12 epsilon13")
def F(xs,j):
    return (sum(xs[:j+1])-(j+1)*xs[j+1])/Q((j+1)*(j+2))
diff=[0,0,0,e12,e13+(gamma-w-z-1+P6)*e12]
res=-(-(a+b+w))*F(diff,2)-F(diff,3)+((-P6+z+w+a+b+1)*e12-e13)/5
res+=(-a+12*b+12-9*gamma-5*w)*e12/45
eq(res,Q(13,180)*(-a+3*b-5*w+3)*e12)
eq(F([0,0,0,e12],2)-e12/9,-Q(13,36)*e12)
print("exact high-moment cancellation: no epsilon13 or P6 in the mixed projected scalar")
