"""Exact checks for the zero-physical-weight extension, no numeric fits."""
from sympy import symbols,integrate,factor,expand,cancel
T,u,x,y,w=symbols("T u x y w")
def I(p,a,b):return integrate(p,(T,a,b))
q0=(T*T-1)*(T-u)**2
q1=T*q0
a0,a1=[I(q,-1,u)/2 for q in (q0,q1)]
b0,b1=[I(q,u,1)/2 for q in (q0,q1)]
assert expand((a0+b0)*b1-(a1+b1)*b0-(1-u*u)**4/180)==0
terminal=(-w*y*y/2)/(x-y)
assert cancel(x*x*terminal/2+x*x*w*y*y/(4*(x-y)))==0
print("Exact split-integral determinant (1-u^2)^4/180 and last-live physical h formula.")

# Independent exact example at the maximal three zero ordinary labels:
# a six-live-label Lobatto rule, extended by three distinct proper zeros.
from flint import fmpq as R, fmpq_poly as P, fmpq_mat as M
U=P([0,1])
B=U*U-1
I0=lambda p:sum((c/(j+1)for j,c in enumerate(p.coeffs())if not j%2),R(0))
L=U**6-R(495,429)*U**4+R(135,429)*U**2-R(5,429)
Z=(U-R(1,10))*(U-R(3,10))*(U-R(3,4))
H=B*L*Z
assert H.gcd(H.derivative()).degree()==0
assert all(not I0(H*U**j)for j in range(3))
kap=P([I0(P(H.coeffs()[j+1:]))for j in range(11)])
assert kap%Z==0 and L.gcd(kap).degree()==0
u0=R(-2,5)
assert H(u0) and -1<u0<1
pol=Z # degree-three multiplier, zero at all three zero physical weights
A=(U-u0)*(kap//Z)
E=M([[((A*U**j)%L)[i]for j in range(6)]for i in range(6)])
assert E.det()
r=E.solve(M([[int(i==0)]for i in range(6)]))
S=P([r[i,0]for i in range(6)])
assert S and S.degree()<=5
assert (((U-u0)*kap*S-pol)%L)==0
C=kap(-1)/H.derivative()(-1)*S(-1)-pol(-1)/((R(-1)-u0)*H.derivative()(-1))
Q=B*(U-u0)**2
out=[]
for q in (Q,U*Q):
    J=(q.integral()(1)-q.integral())/2
    assert (pol*J%((U-u0)*H))[11]==0
    v=I0(S*J)
    assert v==C*I0(q)-pol(u0)/H(u0)*J(u0)
    out.append(v)
assert any(out)
print("Exact maximal-zero nine-label quotient: three zero ordinary weights, live degree-five interpolant and both full Lagrange identities.")
