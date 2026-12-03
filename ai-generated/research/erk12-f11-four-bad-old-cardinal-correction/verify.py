"""Exact generic signed old-cardinal correction, no evaluated near-zero tests."""
from hashlib import sha256
from os import environ
from pathlib import Path
import sympy as S

here=Path(__file__).resolve().parent
for line in (here/"prior.sha256").read_text().splitlines():
    h,name=line.split()
    p=here.parent/name
    if not p.is_dir():
        p=Path(environ["RK_RESEARCH_DIR"])/name
    m=(p/"MANIFEST.sha256").read_bytes()
    assert sha256(m).hexdigest()==h
    for t in m.decode().splitlines():
        d,f=t.split()
        assert sha256((p/f).read_bytes()).hexdigest()==d

X,Y,z,xi=S.symbols("X Y z xi")
I=lambda p:sum(v/(k+1) for (k,),v in S.Poly(p,X).terms())
L3=X**3+sum(v*X**j for j,v in enumerate(S.symbols("l0:3")))
W=X*(1-X)
K=X*(X-z)*L3
N=X**8+sum(v*X**j for j,v in enumerate(S.symbols("n0:8")))
P=(X-1)*(X-z)
U=sum(v*X**j for j,v in enumerate(S.symbols("s0:6")))
Q=P*U
Iz=I(X*L3)
at=lambda f,t:f.subs(X,t)
qz=at(Q,z)
Nz=at(N,z)
assert qz==0
old_cardinal_numerator=I(X*L3*N)+xi
ANz=I(X*L3*(N-Nz))+xi
assert S.expand(old_cardinal_numerator-ANz-Nz*Iz)==0
assert S.expand(S.diff(K,X).subs(X,z)-z*L3.subs(X,z))==0
print("general thirteen-site old cardinal: G_z = A_N(z) + N(z) integral(X L3), including xi")

D=S.cancel(K*(Q-at(Q,Y))/(X-Y))
assert S.expand(D.subs(Y,z)+W*(X-z)*L3*U)==0
DD=S.diff(D,Y).subs(Y,z)
assert S.expand(DD+W*L3*U+(z-1)*at(U,z)*X*L3)==0
# Independent derivative of the original quotient: inspect the
# two rational differentiated terms separately before cancelling.
D1=S.cancel(-K*S.diff(Q,X).subs(X,z)/(X-z))
D2=S.cancel(K*(Q-qz)/(X-z)**2)
assert S.expand(D1+(z-1)*at(U,z)*X*L3)==0
assert S.expand(D2+W*L3*U)==0
assert S.expand(DD-D1-D2)==0
quo,rem=S.div(L3-L3.subs(X,z),X-z,X)
assert rem==0 and S.degree(quo,X)==2
print("generic divided kernel value plus independent two-term derivative; no old weight divided")

A,n,h,b,e,s=S.symbols("A n h b e s")
p=z-1
g=A+n*Iz
diff=p*s*A-n*(-h-p*s*Iz)-p*(s-e)*g
assert S.expand(diff-n*h-p*e*g)==0
assert S.expand((diff-n*h-p*e*b*z*L3.subs(X,z)*n).subs(A,b*z*L3.subs(X,z)*n-n*Iz))==0
print("actual Bezout minus pure derivative gives integral(w S) = -(z-1) b_z z E")

J5=S.Poly(S.jacobi(5,1,1,2*X-1),X).monic().as_expr()
assert all(I(W*J5*X**j)==0 for j in range(5))
assert at(J5,1)*I(X*J5)==I(X*J5**2)>0
# Both first-polynomial degree cases in the common spike calculation.
for h in ((X-1), (X-1)*(X-z)):
    d=S.cancel((h-at(h,Y))/(X-Y))
    assert S.factor(I(X*(X-z)*L3*d*J5)-at((X-z)*L3*d,1)*I(X*J5))==0
print("genuine positive continuous Jacobi terminal factor",I(X*J5))

from fractions import Fraction as F
from math import prod
raw=list(map(F,("-3/2","-2/5","1/12","1/5","5/8","13/16","7/5","1")))
old=list(map(F,("-1/2","1/10","1/2","4/5")))
nodes=raw+old
assert len(set(nodes))==12
den=lambda a:prod(a-b for b in nodes if b!=a)
assert [sum(a**k/den(a) for a in nodes) for k in range(12)]==[0]*11+[1]
r=lambda x:(x-1)*(x-F(1,2))*(x+F(1,7))
s=lambda x:x**5-3*x**3+2*x-1
assert sum(r(a)*s(a)*a**2/den(a) for a in nodes)==0
print("all eleven zero cardinal degrees and top normalization on twelve distinct signed/exterior sites")
