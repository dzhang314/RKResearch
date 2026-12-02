"""Exact raw helper and two-exception centering for the seven-off naked zero."""
from hashlib import sha256
from pathlib import Path
from sympy import Poly, Rational as Q, cancel, expand, symbols
p=Path(__file__).resolve().parents[1]/"dirk14-degree-seven-c2-two-anchor-single-overlap-cap"/"README.md"
assert sha256(p.read_bytes()).hexdigest()=="ab97d7deae1170e833f68dfb37f226d2ce36d8b85b0e0f35c98bd9c2fb5dd8c2"

a,b,Ws,Wlast,H,X,s,dt=symbols("a b Ws Wlast H X s dt")
w_eff=Ws-(a+b)*Wlast/b
assert cancel((Ws-w_eff)*H/(a+b)-Wlast*H/b)==0
assert cancel((Ws-w_eff).subs(b,-a))==0
assert cancel(a*(s*dt-s*s/2)-s*a*(dt-s)-a*s*s/2)==0
assert expand(X**3/2-X**3/3)==X**3/6
assert [13-j for j in range(6)]==[13,12,11,10,9,8]
assert [11-j-1 for j in range(3)]==[10,9,8]
print("Exact one-local-axis primitive budgets, seven-site raw advance and two-copy effective tap identities.")

r,v,g,k,a0,a1,a2=symbols("r v g k a0 a1 a2")
def J(p):
    return sum(c*X**(i+1)/(i+1) for (i,),c in Poly(p,X).terms())
L=X*(a0+a1*X+a2*X*X)
C=X*(X-1)*(X-r)*(X-v)
G=(X-s)*L
I=(1-2*g)*J(J(G))-(X-s)*J(J(L))+2*k*J(J(C))
assert expand(I+2*J(J(J(L)+g*G-k*C)))==0
assert [Poly(p,X).degree() for p in (L,X*L,X**2*L,C,X*C)]==[3,4,5,4,5]
print("Exact double primitive contact identity and all original degree-five scalar/marked inputs.")

y,T,d,p0,p1,p2=symbols("y T d p0 p1 p2")
R=[p0+d+T,p1+d*y+T*s,p2+d*y*y+T*s*s]
B1=p1-y*p0-R[1]+y*R[0]
B2=p2-y*p1-R[2]+y*R[1]
assert expand(B1-T*(y-s))==0
assert expand(B2-T*s*(y-s))==0
assert expand(B2-s*B1)==0
assert expand((y-s)*B1-T*(y-s)**2)==0
assert all(7-k0>=5 for k0 in (1,2))
print("Exact second exceptional raw self and common earlier hidden tap; doubled-center test keeps the earlier mark.")
