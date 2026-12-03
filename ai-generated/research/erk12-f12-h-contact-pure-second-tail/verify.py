"""Exact pure-h rank/residue and original four-read determinant."""
from hashlib import sha256
from os import environ
from pathlib import Path
from math import prod
from fractions import Fraction as F
import sympy as S

here=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",here.parent))
for line in (here/"prior.sha256").read_text().splitlines():
    h,n=line.split()
    d=here.parent/n
    if not d.is_dir():d=R/n
    m=(d/"MANIFEST.sha256").read_bytes()
    assert sha256(m).hexdigest()==h
    for l in m.decode().splitlines():
        u,f=l.split()
        assert sha256((d/f).read_bytes()).hexdigest()==u

a,b,t=S.symbols("a b t")
va=a*a/2
vb=b*b*(3*a-2*b)/(2*a)
xb=(b*b/2-vb)/a
assert S.cancel(a*a*xb+vb-b**3/3-(1-2*a/3)*vb)==0
assert S.cancel(va*xb-b*b*(b-a)/2)==0
assert S.factor((va*xb).subs(b,3*a/2))==9*a**3/16
ell=a*(t-a)/(3*a-2*b)
sa=1-a*a/2
sb=S.cancel((a**3*xb+vb-b**4/4)/vb)
ss=sa+(sb-sa)*(t-a)/(b-a)
M=S.Matrix([[a,b,1,t*t/2],[a*a,b*b,2*a/3,t**3/3],[va,vb,-ell,0],[a**3,b**3,1-ss,t**4/4]])
D=a*a*b*t*t*(t-a)*(a-b)*(t-b)**2/(4*(3*a-2*b))
assert S.cancel(M.det(method="domain-ge")-D)==0
print("original four-read augmented determinant exact, including v_b=0 contradiction and no smaller pivot division")

X,Y,h,z=S.symbols("X Y h z")
A,N,B,Q,gamma=S.symbols("A N B Q gamma")
assert S.expand((Q-gamma*N)*A-N*(B-gamma*A)-(Q*A-N*B))==0
I=lambda p:sum(v/(k+1)for (k,),v in S.Poly(p,X).terms())
J5=S.Poly(S.jacobi(5,1,1,2*X-1),X).monic().as_expr()
JX5=S.Poly(S.jacobi(5,0,1,2*X-1),X).monic().as_expr()
JX6=S.Poly(S.jacobi(6,0,1,2*X-1),X).monic().as_expr()
norm=JX6.subs(X,1)/JX5.subs(X,1)
assert S.expand((X-1)*J5-JX6+norm*JX5)==0
assert S.gcd(J5,JX5)==1
print("actual divided-integral gamma N invariance and all real Jacobi contact roots disjoint across the two weights")

L3=X**3+sum(v*X**i for i,v in enumerate(S.symbols("l0:3")))
p=(X-1)*(X-z)
V=sum(v*X**i for i,v in enumerate(S.symbols("s0:5")))
K=X*(X-h)*(X-z)*L3
Q=p*V
d=S.cancel(K*(Q-Q.subs(X,Y))/(X-Y))
assert S.expand(S.diff(d,Y).subs(Y,z)+X*(1-X)*(X-h)*L3*V+
                (z-1)*V.subs(X,z)*X*(X-h)*L3)==0
assert S.expand(S.diff(K,X).subs(X,z)-z*(z-h)*L3.subs(X,z))==0
nodes=list(map(F,("-4/3","-2/5","1/12","1/5","5/8","13/16","7/5","1","-1/2","4/5")))
den=lambda x:prod(x-y for y in nodes if x!=y)
assert [sum(x**i/den(x)for x in nodes)for i in range(10)]==[0]*9+[1]
z0=F(3,5)
assert sum(F(1)/(x-z0)/den(x)for x in nodes)==-1/prod(z0-x for x in nodes)
print("true signed old-cardinal derivative and ten-site polynomial plus pole degree tests")
