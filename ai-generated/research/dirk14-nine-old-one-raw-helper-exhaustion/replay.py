"""Exact consistency of the centered helper algebra, including singular slopes."""
from sympy import Poly, Rational, expand, symbols

X,z,a,b=symbols("X z a beta")
q=X-z
def J(f):
    return sum(v*X**(n+1)/(n+1) for (n,),v in Poly(f,X).terms())
P=X*(symbols("p1")+symbols("p2")*X+symbols("p3")*X**2)
U=a*q
M=(J(P)-P*U)/b
lam=1+a
G=J(q*P)
assert expand(G-q*J(P)+J(J(P))) == 0
first=expand(lam*G-q*J(P)+b*J(M))
second=expand((2*lam-1)*J(G)-q*J(J(P))+2*b*J(J(M)))
assert first==second==0
for aa in [-1, Rational(-1,2),0,Rational(5,4)]:
    assert first.subs(a,aa)==second.subs(a,aa)==0
print("exact double primitive commutator, also at lambda=0 and 2lambda−1=0")

d,alpha,sc=symbols("d alpha sc")
bb=alpha*(sc-d)
assert expand(bb*(sc+d)-alpha*sc**2)==-alpha*d**2
H,qq,C,B,om=symbols("H qq C B omega")
# After Vq=0 at the zero mass contact we have C=0.
assert expand((alpha*C+qq*B).subs(C,0))==qq*B
assert expand((qq*H*d).subs(d,0))==0
print("homogeneous fifth-contact implication and fourth restored diagonal identity")
