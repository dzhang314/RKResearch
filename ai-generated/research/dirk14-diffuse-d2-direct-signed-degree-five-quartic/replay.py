#!/usr/bin/env python3
import sympy as S
x,t,a,b,c=S.symbols("x t a b c")
h=S.symbols("h0:10")
p=S.symbols("p0:5")
H=t**10+sum(z*t**j for j,z in enumerate(h))
P=sum(z*t**j for j,z in enumerate(p))
L=t*(t-1)*(t-a)*(t-b)
at=lambda p:p.subs(t,x)
def dd(p):
    q,r=S.div(p-at(p),t-x,t)
    assert r==0
    return q
lhs=at(P)*dd(L*H)-P*L*dd(H)+L*H*dd(P)
rhs=at(H)*(L*dd(P)+at(P)*dd(L))
assert S.expand(lhs-rhs)==0
assert S.Poly(dd(P),x).degree()==3
print("Exact generic quotient identity for monic degree ten and arbitrary polynomial of degree at most four.")

j5,j6=[S.Poly(S.jacobi(n,1,1,2*t-1),t,domain=S.QQ).monic().as_expr()for n in (5,6)]
def mom(p):
    V=S.Poly(p,t)
    return S.expand(sum(z/(j+1)for (j,),z in V.terms()))
mu=lambda p:mom(t*(1-t)*p)
for n,j in ((5,j5),(6,j6)):
    assert all(mu(t**i*j)==0 for i in range(n))
j7=S.Poly(S.jacobi(7,1,1,2*t-1),t,domain=S.QQ).monic().as_expr()
q,r=S.div(j7,j6,t)
beta=-S.Poly(r,t).LC()
assert q==t-S.Rational(1,2) and S.expand(r+beta*j5)==0
norm=mu(j5*j5)
assert norm>0
proj=S.Poly(mom(t*(t-1)*(j6+c*j5)*dd(H)),x)
assert proj.degree()==4 and proj.nth(4)==-c*norm
assert S.Poly(mom(L*H*dd(P)),x).degree()==3
print("Exact first-term leading coefficient -c times the positive Jacobi norm; all higher coefficients zero.")
print("Conditional quartic paired numerator only, no scalar or stage existence.")
