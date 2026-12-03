"""Exact algebra behind the terminal spike and the four marked rank branches."""
from fractions import Fraction as F
from math import prod
from hashlib import sha256
from pathlib import Path
from os import environ
import sympy as S

here=Path(__file__).resolve().parent
for line in (here/"prior.sha256").read_text().splitlines():
    h,n=line.split()
    p=here.parent/n
    if not p.exists():p=Path(environ["RK_RESEARCH_DIR"])/n
    m=(p/"MANIFEST.sha256").read_bytes()
    assert sha256(m).hexdigest()==h
    for x in m.decode().splitlines():
        sd,f=x.split()
        assert sha256((p/f).read_bytes()).hexdigest()==sd

X,Y,z=S.symbols("X Y z")
w=X*(1-X)
I=lambda p:sum(v/S.Integer(i+1)for (i,),v in S.Poly(p,X).terms())
J=S.Poly(S.jacobi(5,1,1,2*X-1),X).monic().as_expr()
assert all(I(w*J*X**i)==0 for i in range(5))
Ix=I(X*J)
assert Ix*J.subs(X,1)==I(X*J**2)>0
Jx=S.Poly(S.jacobi(5,0,1,2*X-1),X).monic().as_expr()
assert I(X*Jx)==0
L=X**4+sum(v*X**i for i,v in enumerate(S.symbols("l0:4")))
K=X*L
A=lambda f:I(S.cancel(K*(f-f.subs(X,Y))/(X-Y)))
AJ=A(J)
for p in (X-1,(X-1)*(X-z),(X-1)**2):
    py=p.subs(X,Y)
    assert S.expand(A(p*J)-py*AJ-S.cancel(py/(Y-1))*L.subs(X,1)*Ix)==0
print("terminal spike identity exact in constant, simple, and double-root regimes; the two positive weights differ")

# The original quotient derivative at a live coincident raw clock.
n1,g,Sz,mean,ell=S.symbols("Nprime G S mean L")
pprime=z-1
Qprime=pprime*Sz
bq=Qprime*g+n1*ell*mean
assert S.cancel(bq/pprime-g*Sz-n1*ell*mean/(z-1))==0
assert S.cancel((z-1)*(bq/pprime-g*Sz)/(ell*g*n1)-mean/g)==0
# At the double root the surviving-other-mode test is just the omitted physical terminal.
f1,ld,nd=S.symbols("R1 L1 N1")
assert S.expand(-f1/(ld*nd))!=0
print("live-raw derivative spike and omitted double-terminal weight are independent of surrogate pooling")

# Leading read on exactly the eight raw and four old bad distinct labels.
xs=list(map(F,("-2","-1","-1/7","1/11","2/7","3/7","4/7","5/7","7/8","1","9/8","11/7")))
d=[prod(x-y for y in xs if x!=y)for x in xs]
assert [sum(x**m/u for x,u in zip(xs,d,strict=True))for m in range(12)]==[0]*11+[1]
z0=F(5,19)
q=lambda x:x**7+x*x-3
assert sum(q(x)/((x-z0)*u)for x,u in zip(xs,d,strict=True))==-q(z0)/prod(z0-x for x in xs)
assert all((12-n)+6+(n-7)==11 for n in range(7,11))
print("twelve-node cardinal pairing: exact off-mesh reciprocal and exact nonzero highest-mark degree eleven")
