"""Independent exact raw-contact correction and two-spike rank."""
from hashlib import sha256
from os import environ
from pathlib import Path
from fractions import Fraction as F
from math import prod
import sympy as S

here=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",here.parent))
for r in (here/"prior.sha256").read_text().splitlines():
    h,n=r.split()
    d=here.parent/n
    if not d.is_dir():d=R/n
    m=(d/"MANIFEST.sha256").read_bytes()
    assert sha256(m).hexdigest()==h
    for t in m.decode().splitlines():
        g,f=t.split()
        assert sha256((d/f).read_bytes()).hexdigest()==g

X,Y,h=S.symbols("X Y h")
I=lambda p:sum(v/(k+1)for (k,),v in S.Poly(p,X).terms())
L=X**4+sum(a*X**i for i,a in enumerate(S.symbols("l0:4")))
K0=X*L
N0=(X-1)*(X**5+sum(a*X**i for i,a in enumerate(S.symbols("n0:5"))))
N=(X-h)*N0
R0=sum(a*X**i for i,a in enumerate(S.symbols("r0:6")))
Q=(X-1)*R0
at=lambda q,t:q.subs(X,t)
integrand=S.Poly(S.cancel((at(Q,Y)*N-Q*at(N,Y))/(X-Y)),Y)
assert integrand.degree()==6 and S.expand(integrand.nth(6)-Q)==0
assert S.expand(at(S.diff(N,X),1)-(1-h)*at(S.diff(N0,X),1))==0
assert S.expand(S.diff(integrand.as_expr(),Y).subs(Y,1)-
                (at(R0,1)*S.cancel(N/(X-1))-
                 at(S.diff(N,X),1)*R0))==0
assert S.expand((1-h)*I(K0*R0)+I(K0*Q)-I(K0*(X-h)*R0))==0
assert S.cancel(at(N0,h)/at(S.diff(N,X),h))==1
print("generic seven-raw contact cardinal, true sixth coefficient and derivative at terminal")

J5=S.Poly(S.jacobi(5,1,1,2*X-1),X).monic().as_expr()
h0=S.Rational(1,2)
V=S.cancel(J5/(X-h0))
a,b,c,d,p,e,r,eta=S.symbols("a b c d p delta r eta")
assert S.factor(I(X*L*J5*(a+b*X))-
                L.subs(X,1)*I(X*J5)*(a+b))==0
assert S.factor(V.subs(X,1)*V.subs(X,h0)*(1-h0))!=0
assert S.factor(p*(r+eta)/(p+e)-r-(p*eta-e*r)/(p+e))==0
print("actual independent evaluation at terminal and half-contact; both signed spike factors")

nodes=list(map(F,("-4/3","-2/5","1/12","1/5","1/2","13/16","7/5","1","-1/2","1/10","4/5")))
assert len(set(nodes))==11
den=lambda x:prod(x-y for y in nodes if x!=y)
assert [sum(x**j/den(x)for x in nodes)for j in range(11)]==[0]*10+[1]
for j in (1,2):
    a,b,c=S.Poly(I(X*(1-X)**j*(X-h)**2),h).all_coeffs()
    assert a>0 and 4*a*c-b*b>0
print("eleven actual cardinal labels and both exact signed-exterior singular positivity tests")
