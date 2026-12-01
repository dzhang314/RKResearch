#!/usr/bin/env python3
"""Rational identities for the true four-leader C(2) quiet-row obstruction."""
from sympy import Matrix, Poly, QQ, Rational as Q, factor, symbols

t,s,d0,d1,u,a,b,c=symbols("t sigma d0 d1 u a b c")
K=QQ.frac_field(s)
p=lambda a:Poly(a,t,domain=K)
X=p(t)
A=p(t**3-s*t**2+Q(6,5)*(s-1)*t-(3*s-4)/10)
P=X*A
E=P.integrate()
T=(X*P).integrate()
F=T-X*E
I=lambda p:p.integrate().eval(1)
assert E.eval(1)==T.eval(1)==0
assert A.eval(0)==(4-3*s)/10 and A.eval(1)==(2-s)/10
assert P.degree()==4 and P.LC()==1 and P.eval(0)==0
assert I(X**2*P)==(12-7*s)/4200
assert I(X**2*P).subs(s,Q(12,7))==0

e,f=E.exquo(X),F.exquo(X)
cols=[e.rem(A),(X*e).rem(A),f.rem(A)]
mat=Matrix([[g.nth(i) for g in cols] for i in range(3)])
assert factor(mat.det())==-(s-2)**2*(3*s-4)**2*(7*s-12)/12000000

# With k=1/5-d1 the exact hull is monic; the two moments use no
# inverse of the reduced equations. The linear d0,d1 are arbitrary.
K2=QQ.frac_field(s,d0,d1)
p2=lambda e:Poly(e,t,domain=K2)
X,E,T,P=map(p2,[X,E,T,P])
D=p2(d0+d1*t)
kap=K2.from_sympy(Q(1,5)-d1)
C5=(E-P*D).mul_ground(K2.one/kap)
assert C5.degree()==5 and C5.LC()==1
assert C5.integrate().mul_ground(kap)==(X-p2(d0))*E-p2(1+d1)*T
assert I(C5)==0
assert factor(K2.to_sympy(kap)*I(X*C5)+(d1+Q(1,2))*I(X**2*P))==0

# Earlier third-leader trapezoid primitive; use a general monic cubic
# factor rather than the just-solved nodal data.
K3=QQ.frac_field(u,a,b,c)
p3=lambda e:Poly(e,t,domain=K3)
X,C4=p3(t),p3(t*(t**3+a*t**2+b*t+c))
C5=p3(t-u)*C4
rhs=I(C4)*(1-u)**2/2-I(p3(t-u)*C5)/2
assert (I(p3(t-u)*C4.integrate())-rhs).expand()==0
M=Matrix([[Q(1,i+j+2) for j in range(3)] for i in range(3)])
assert M.det()==Q(1,43200)

print("four-leader quotient determinant and both singular clock exclusions: exact")
print("first quiet diagonal identity and degree-six predecessor lift: exact")
print("earlier quartic primitive integral and final uniqueness: exact")
