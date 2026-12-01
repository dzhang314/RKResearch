"""Exact outside induction when both true D1 and D2 are vertical."""
from sympy import Poly, Rational as Q, S, cancel, div, integrate, symbols

z,u,t,H=symbols("z u t H")
J=lambda p,v:integrate(p,(t,0,v))
sr=Q(9,8)
sz=z*z*(9-z)/(24*(z-1))
d=Q(9,4)
s1=Q(1,2)
p1=2*sz
p2=(-z*z/2-p1*(1-z))/(3-z)
p3=z-p1-p2
assert cancel(p1+p2*9+p3*z*z-z**3/3)==0
T0=(d+(3-d)*27-Q(81,4))/sr
T1=(p1+p2*27+p3*z**3-z**4/4)/sz
R0=(d*s1+(3-d)*sr)/sr
R1=(p1*s1+p2*sr+p3*sz)/sz
T=cancel(T0+(t-3)*(T1-T0)/(z-3))
R=cancel(R0+(t-3)*(R1-R0)/(z-3)-1)
C=(t-3)*(t-z)
V1=cancel(sr+(t-3)*(sz-sr)/(z-3))
K=lambda p:cancel(Poly(p,t).nth(3)*T-2*p.subs(t,1))
b=J((t-u)*C,u)
q=cancel(K((t-u)*C).subs(t,u))
theta=(H-V1.subs(t,u))/C.subs(t,u)
m=cancel(J(V1,u)+theta*J(C,u)+H*(K(V1).subs(t,u)+theta*K(C).subs(t,u)-R.subs(t,u)))
M=Poly(cancel(C.subs(t,u)*m),H)
D=z*z-18*z+9
N=D*u+6*z*(z+3)
assert cancel(q*q*M.nth(0)-b*q*M.nth(1)+b*b*M.nth(2)+u*u*C.subs(t,u)**2*N*N/
              (36*(z-9)**2*(z-1)))==0
assert cancel(N.subs(u,1)-(7*z*z+9))==0
assert cancel(q.subs(u,0)-2*z*(z+3)/(z-9))==0
assert cancel(m.subs({u:0,z:-3})+16*H*H/9)==0
print("Exact true first-exterior triple clock and third kernel square; origin and first virtual return at u=1 excluded.")

w=-6*z*(z+3)/D
hw=-9*z*z*(z-9)*(z+3)*(z*z-12*z+9)/D**3
pol=5*z*z-66*z+45
assert cancel(q.subs(u,w)+2*z*(z+3)*pol/((z-9)*D))==0
assert cancel(b.subs(u,w)+q.subs(u,w)*hw)==0
assert cancel(K(C)+4*(z-1))==0
diff=Poly(cancel(M.as_expr().subs(u,w)-K(C)*(H-hw)**2),H)
assert diff.nth(2)==0
assert cancel(diff.nth(1)-pol*6*z*z*(z-3)**2*(z+3)/D**3)==0
assert cancel(diff.nth(0)-pol*54*z**4*(z-9)*(z-3)**2*(z+3)**2*(z*z-12*z+9)/D**6)==0
V=cancel(V1+(hw-V1.subs(t,w))*C/C.subs(t,w))
W=(t-w)*C
F=cancel(K(V)-R)
U=K(W)
k=cancel(Poly(V,t).nth(2)*(Q(1,3)+Poly(F,t).nth(1)))
R3,rem=div(cancel(J(W,t)+V*U),W,t)
assert cancel(rem)==0 and cancel(J(V,t)+V*F-k*W)==0
assert cancel(k+z*(z-3)**2*(z+3)/(9*(z-9)*(z-1)**2*D))==0
E=cancel(F*R3-k*U)
assert cancel(E+t*(D*t+6*z*(z+3))/(12*(z-9)*(z-1)))==0
assert cancel(E.subs(t,1)+(7*z*z+9)/(12*(z-9)*(z-1)))==0
print("Original late polar height identity and exact fourth/true-return collision, without a numerical discriminant assumption.")
