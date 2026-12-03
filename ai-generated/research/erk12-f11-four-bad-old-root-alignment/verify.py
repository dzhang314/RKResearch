"""Exact signed spikes, old derivative and positive Radau arithmetic."""
from hashlib import sha256
from pathlib import Path
from os import environ
from fractions import Fraction as F
from math import prod
import sympy as S

d=Path(__file__).resolve().parent
for line in (d/"prior.sha256").read_text().splitlines():
    h,n=line.split()
    p=d.parent/n
    if not p.exists():p=Path(environ["RK_RESEARCH_DIR"])/n
    m=(p/"MANIFEST.sha256").read_bytes()
    assert sha256(m).hexdigest()==h
    for a in m.decode().splitlines():
        sd,f=a.split()
        assert sha256((p/f).read_bytes()).hexdigest()==sd

r1,rz,D,L1,G1,N1,uz,Sz,z,Lz,Nz=S.symbols("r1 rz D L1 G1 N1 mu Sz z Lz Nz")
actual=-rz*uz/(z*Lz*Nz); nominal=rz*Sz/(Lz*Nz)
err=actual-nominal
e0=r1*D/(L1*G1*N1)+err
e1=r1*D/(L1*G1*N1)+z*err
assert S.cancel(e1-e0+(z-1)*rz*(Sz+uz/z)/(Lz*Nz))==0
print("separate actual paired marks 0 and 1 give the stated signed old and terminal spikes")

X,Y=S.symbols("X Y")
w=X*(1-X)
a=S.symbols("s0:6")
S0=sum(v*X**j for j,v in enumerate(a))
L3=X**3+sum(v*X**j for j,v in enumerate(S.symbols("l0:3")))
K=X*(X-z)*L3
Q=(X-1)*(X-z)*S0
A=S.cancel(K*(Q-Q.subs(X,Y))/(X-Y))
target= -w*L3*S0-(z-1)*S0.subs(X,z)*X*L3
assert S.expand(S.diff(A,Y).subs(Y,z)-target)==0
assert S.Poly(S.cancel((L3-L3.subs(X,z))/(X-z)),X).degree()==2
print("actual old-node derivative p'(z)P(z) uses the exact divided kernel, without dividing by old mass")

I=lambda p:sum(v/(i+1)for (i,),v in S.Poly(p,X).terms())
J=S.Poly(S.jacobi(5,1,1,2*X-1),X).monic().as_expr()
assert all(I(w*J*X**i)==0 for i in range(5))
z0=S.Rational(1,2)
Uz=S.cancel(J/(X-z0))
assert S.Poly(Uz,X).degree()==4 and Uz.subs(X,z0)!=0
assert I(w*Uz**2)==Uz.subs(X,z0)*I(w*Uz)>0
W=I(w*Uz)/((1-z0)*Uz.subs(X,z0))
assert I(X*(1-X)*Uz)/((1-z0)*Uz.subs(X,z0))==W and W>0
B=(X-1)*J
assert all(I(X*B*X**i)==0 for i in range(5))
print("positive X Radau, exact degree-ten division at center, weight",W)
