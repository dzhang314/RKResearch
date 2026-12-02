"""Exact contact-generation and independent-mean polynomial checks."""
import sympy as S
X,T=S.symbols('X Theta')
Q=S.Rational
v=T*(12*T*T-45*T+40)/(15*(T-2)**2)
A=v/T; B=2/T; w=v**3*(3*v*v-15*v+20)/16
L=lambda f:S.factor(f.subs(X,A)-w*f.subs(X,B))
g=[S.diff(X**(j+2)*(X-1)**2,X).expand()for j in range(3)]
R=list(map(L,g));s=S.factor(R[1]/R[0]);e=Q(5,2)
assert s.subs(T,e)==2 and S.diff(s,T).subs(T,e)==Q(28,3)
assert [p.subs(T,e)for p in R]==[Q(1,27),Q(2,27),Q(32,405)]
assert L(X*(X-1)).subs(T,e)==-Q(11,162)
P=g[1]-2*g[0]
assert S.factor(P-X*(X-1)*(5*X*X-11*X+4))==0
assert S.factor(S.integrate(P,X)-X*X*(X-1)**2*(X-2))==0
assert P.subs(X,2)==4
K=X*(X-1)*(2*X-1)
H=[K*(9*X-2),K*(45*X*X-150*X+32)]
assert S.integrate(P,(X,0,1))==S.integrate(P,(X,0,2))==0
assert S.Matrix([[S.integrate(p,(X,0,x))for p in H]for x in (Q(1,2),1)]).det()==Q(7,1280)
assert R[1].subs(T,e)**2-R[0].subs(T,e)*R[2].subs(T,e)==Q(1,27)**2*Q(28,15)
print("Exact projected old mode, two primitive preservations, nonzero mean determinant")
print("Genuine moving contact ratio σ=2, σ'=28/3 at guarded Θ=5/2")
