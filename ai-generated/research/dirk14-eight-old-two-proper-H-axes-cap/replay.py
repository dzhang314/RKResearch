"""Unscaled Simpson and two original later-cardinal determinants."""
from math import prod
from sympy import Poly, Rational as Q, cancel, symbols

X,d,y,r,u,v=symbols("X d y r u v")
J=lambda p,x:Poly(p,X).integrate().as_expr().subs(X,x)
Ld=lambda S,a:prod((X-b)/(a-b) for b in S if b!=a)
hull=lambda S:prod(X-b for b in S)
C3=hull([0,d,y])
assert cancel(J(C3,y)-y**3*(2*d-y)/12)==0
assert cancel(J(X*C3,y).subs(y,2*d)+4*d**5/15)==0
assert cancel(J(Ld([0,d,y],d),y).subs(y,2*d)-4*d/3)==0
ua=hull([0,1,2,u])
assert cancel(-J(ua,u)-J(Ld([0,1,2,u],1),u)/5-u**3*(u-2)**3/(20*(u-1)))==0
print("Exact pure Simpson comparison: no first unequal return before an exterior.")

S=[0,d,y,u];P=hull(S);L=Ld(S,d)
assert cancel(J(P,y)*J(L,u)-J(P,u)*J(L,y)
              +u**3*y**3*(y-u)**3/(120*d*(u-d)*(y-d)))==0
print("The two true quartic-cardinal equations forbid an unequal return between the first two exteriors.")

S=[0,1,r,u]
l1,lr=[cancel(J(Ld(S,q),u)) for q in (1,r)]
assert cancel(lr-u**3*(2-u)/(12*r*(r-1)*(r-u)))==0
rho=cancel(-l1/lr);b=cancel(-J(hull(S),u)/lr)
S=S+[v]
L1,Lr=[Ld(S,q) for q in (1,r)]
a,c=J(L1,v),J(Lr,v)
k,m=Poly(L1,X).nth(4),Poly(Lr,X).nth(4)
assert cancel(a*(1-b*m)+(rho+b*k)*c
              -v**3*(u-v)**3/(10*(r-v)*(u-2)*(u-1)*(v-1)))==0
print("Exact undivided second-exterior residual: the two proper H groups cannot stay flat.")
