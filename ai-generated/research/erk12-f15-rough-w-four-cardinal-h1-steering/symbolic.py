"""Exact determinant normalization and the common quadratic elimination."""
from sympy import Matrix,expand,symbols
C0,C1,C2,A0,A1,A2,B0,B1,B2,D0,D1,D2=symbols("C0 C1 C2 A0 A1 A2 B0 B1 B2 D0 D1 D2")
C=Matrix([[C0,C1,C2]]);A=Matrix([[A0,A1,A2]])
B=Matrix([[B0,B1,B2]]);D=Matrix([[D0,D1,D2]])
r,s,Ka,Kb,g,H0,t=symbols("r s Ka Kb g H0 t")
LB=r*A+s*B
LO=A-t*D
det=lambda a,b,c:a.col_join(b).col_join(c).det()
E=LB[:,:2];L=C[:,:2].col_join(E).det()
assert expand(det(C,LB,LO)-s*det(C,B,A)+t*r*det(C,A,D)+t*s*det(C,B,D))==0
Y=expand((g*r*det(C,LB,LO)-H0*g*r*L).subs(t,(r*Ka+s*Kb)/(g*r)))
EdA=C[:,:2].col_join(A[:,:2]).det();EdB=C[:,:2].col_join(B[:,:2]).det()
a=-Ka*det(C,A,D)-H0*g*EdA
b=s*(g*det(C,B,A)-Ka*det(C,B,D)-Kb*det(C,A,D)-H0*g*EdB)
c=-s*s*Kb*det(C,B,D)
assert expand(Y-a*r*r-b*r-c)==0
p,q,r,l,m,n,x=symbols("p q r l m n x")
P=p*x*x+q*x+r;K=l*x*x+m*x+n
assert expand(p*K-l*P-(p*m-l*q)*x-p*n+l*r)==0
print("exact rational: uneliminated original H1 determinant is at most quadratic in the true feed release")
print("exact rational: linear subresultant and its retained nonzero guard")
