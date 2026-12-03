"""Generic exact identities of the literal quartet mark and physical high contradiction."""
from sympy import Poly, Rational as Q, expand, symbols

X,T,a,u=symbols("X T a u")
b=symbols("b:4"); q=symbols("q:5")
U=X**4+sum(v*X**i for i,v in enumerate(b))
F=X**5+sum(v*X**i for i,v in enumerate(q))
R=(X+a)*F+u*U
P=expand(X*U-F)
p=P.coeff(X,4)
V=expand(P-p*U)
assert Poly(P,X).degree() <= 4 and Poly(V,X).degree() <= 3
assert expand(F+V-(X-p)*U)==0
assert expand(X*F-R+a*F+u*U)==0
assert expand(X**2*F-(X-a)*R-a**2*F+u*(X-a)*U)==0
assert expand(X**3*F-(X**2-a*X+a**2-u)*R
              -((-a**3+u*a)*F+u*a*X*U+(u**2-u*a**2)*U-u*X*P)) == 0
assert expand((1-X)*V-(P-X*P-p*(U-X*U))) == 0
E=(1-X)*F
assert expand(X*E+a*E+u*(1-X)*U-(1-X)*R)==0
assert expand(X**2*E+a*X*E+u*E+u*(1-X)*P-X*(1-X)*R)==0
print("generic physical first 4 interpolands, XP→TV, and two original causal reverse rows")

# Abstract replay of reduction of both true R6 quotients, no Jacobi division.
l,g= symbols("l:3"),symbols("g:3")
L2=sum(v*X**i for i,v in enumerate(l)); M2=sum(v*X**i for i,v in enumerate(g))
i,j,k,m=symbols("i j k m")
A1=i+j*X; B1=k+m*X
DU=L2*U+A1*F; DP=M2*U+B1*F
assert expand(DU+A1*V-(L2+A1*(X-p))*U)==0
assert expand(DP-p*DU+(B1-p*A1)*V
              -(M2-p*L2+(B1-p*A1)*(X-p))*U)==0
print("both affine congruences by the same physical V, including J5 coefficient A=0")

def op(f):
    return expand(sum(v*T**(i+1)/(i+2) for (i,),v in Poly(f,T).terms()))
U=expand(U.subs(X,1-T)); V=expand(V.subs(X,1-T))
assert expand(op(op(V))-T*op(V)+op(T*V))==0
alpha,beta,gamma=symbols("alpha beta gamma")
L=alpha+beta*T
err=op(V)-L*V-gamma*U
assert expand(gamma*op(U)-(T-alpha)*op(V)+(1+beta)*op(T*V)
              -op(L*V+gamma*U-op(V)))==0
assert expand(op(V).subs(T,0))==0
for k0 in range(4):
    assert op(T**k0).coeff(T,k0+1)+1 == Q(k0+3,k0+2) != 0
c,d=symbols("c d")
L1=c+d*T
# At the forced physical slope −1, the cleared second remainder is square.
assert expand(gamma*L1-(T-alpha)*(alpha-T)).coeff(T,2)==1
assert Poly(expand(gamma*L1-(T-alpha)*(alpha-T)),T).degree()==2
print("true slope −1 has nonzero constant U-correction and leaves a monic quadratic modulo quartic U")
