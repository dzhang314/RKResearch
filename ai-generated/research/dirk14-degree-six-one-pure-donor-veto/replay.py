import sympy as S

t,e=S.symbols("t e")
Q=S.Rational
J=lambda p:S.Poly(p,t).integrate().as_expr()
I=lambda p:J(p).subs(t,1)
L=t*(t-1)*(t-e)
c=[S.expand(I(t**j*L))for j in range(4)]
assert c[0]==(2*e-1)/12 or S.expand(c[0]-(2*e-1)/12)==0
G=[S.expand(L*(c[0]*t**j-c[j]))for j in (1,2,3)]
for p in G:assert S.expand(I(p))==0
R1=-3*e**2+2*e*t+2*e-t
R2=-35*e**2*t-14*e**2+24*e*t*t+32*e*t+10*e-12*t*t-5*t
core=t**4*(t-e)*(2*e-1)*(t-1)**4
assert S.expand(J(G[0])*G[1]-J(G[1])*G[0]-core*R1/4320)==0
assert S.expand(J(G[0])*G[2]-J(G[2])*G[0]-core*R2/30240)==0
assert S.expand(S.resultant(R1,R2,t)-3*e*e*(e-1)**2*(2*e-1))==0
assert S.expand(J(G[0]).subs(t,e)+e**3*(e-1)**3/120)==0

Lh=L.subs(e,Q(1,2))
Gh=Lh*(t*t-t)
assert I(Lh)==I(Gh)==0
assert S.expand(J(Lh)*Gh-J(Gh)*Lh-t**4*(t-1)**4*(2*t-1)/24)==0
assert J(Lh).subs(t,Q(1,2))==Q(1,64)
P0=t*(t-1)*(5*t*t-5*t+1)
P1=t*(t-1)*(14*t**3-21*t*t+9*t-1)
assert I(P0)==I(P1)==0
assert S.expand(3*(J(P0)*P1-J(P1)*P0)-t**4*(t-1)**4*(7*t*t-7*t+2))==0
print("Degree-six integral-plus-three-site primitive gate: generic resultant, same-clock primitive, half-site pair and endpoint repeats all exact.")
