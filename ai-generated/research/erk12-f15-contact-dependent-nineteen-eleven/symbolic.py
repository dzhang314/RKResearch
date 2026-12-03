"""Exact characteristic-zero receipts for the dependent raw block and paid low marks."""
from sympy import QQ, Rational as Q, S, diff, factor, integrate, symbols
from reduced import jacs

A,B,S0,lA,lB,lW,m0,u,v,eps,r=symbols("A B S lA lB lW m0 u v eps r")
def eq(x,y=0):
    assert factor(x-y)==0,(x,y)

Mwb=B**2/(2*S0)
Mwa=A**2*(3*B-2*A)/(2*B*S0)
Mba=A**2*(A-B)/B**2
qa=lA*(B**2*Mba+S0**2*Mwa-A**3/3)
qb=lB*(S0**2*Mwb-B**3/3)
na,n_b=lA*Mwa/lW,lB*Mwb/lW
kap=lW*S0*(S0-2*B/3)
eq(B*Mba+S0*Mwa,A**2/2);eq(S0*Mwb,B**2/2)
eq(qa,kap*na);eq(qb,kap*n_b)
eq(B*(A**2/2-S0*v)+(2*B*S0/3)*v-A**3/3,
   A**2*B/2-B*S0*v/3-A**3/3)
kb=m0/(lB*B)
vb=kb/(A-B);va=-n_b*vb/na
eq(lA*Mba*va/lB,-B*kb/(3*B-2*A))
da=lA*(B**3*Mba+S0**3*Mwa-A**4/4)
db=lB*(S0**3*Mwb-B**4/4)
eq(da*va+db*vb,m0*B**2*(A-B)/(4*(3*B-2*A)))
eq((da*va+db*vb+13*eps/36).subs(eps,-9*m0*B**2*(A-B)/(13*(3*B-2*A))))
print("raw chronology d0 completion, eta quiet pair, signed dependent rho, tau and original third covariance gate")

X,q=symbols("X q")
record=jacs(Q(1))
from reduced import add,mul,scale
record.append(add(mul([-Q(1,2),Q(1)],record[6]),scale(record[5],-Q(9513504,154594440))))
J=[sum(c*X**i for i,c in enumerate(a))for a in record]
norms=[6,120,2100,35280,582120,9513504,154594440]
for i in range(8):
    for k in range(i):
        eq(integrate(X*(1-X)*J[i]*J[k],(X,0,1)))
    if i<7:eq(integrate(X*(1-X)*J[i]**2,(X,0,1)),1/Q(norms[i]))
eq(1-q**3*(3*q*q-15*q+20)/16,-(q-2)**3*(3*q*q+3*q+2)/16)
print("28 true monic Jacobi cross moments, seven exact inverse norms, physical low functional factor")

a,b,w,z,h=symbols("a b w z h")
K5=sum(symbols("k0:5")[i]*X**i for i in range(5))+X**5
P=K5*(X-h)*(X-q)
Pstar=(X-z)*P
raw=(X-a)*(X-b)*(X-w)*(X-1)
eq(raw.subs(X,a));eq(raw.subs(X,b));eq(raw.subs(X,w));eq(raw.subs(X,1))
L8,L7=symbols("L8 L7")
pp=L8*X**8+L7*X**7
eq(((1-X)**3*integrate(pp,X)).as_poly(X).nth(12),-L8/9)
eq(((1-X)**4*pp/4).as_poly(X).nth(12),L8/4)
eq(((1-X)*J[3]*pp).as_poly(X).nth(12),-L8)
eq(((1-X)*J[4]*pp).as_poly(X).nth(13),-L8)
eq(((1-X)*J[4]*pp).as_poly(X).nth(12),3*L8-L7)
print("actual degree-twelve third-covariance and lower degree-four scalar error coefficients")
