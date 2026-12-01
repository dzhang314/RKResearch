"""Exact polynomial certificate for the moving actual sixth and separated seventh."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path

from sympy import Poly, QQ, Rational as Q, prod, interpolate, symbols, sqrt

root=Path(__file__).resolve().parent.parent
with redirect_stdout(StringIO()):
    m=run_path(str(root/"dirk14-degree-six-independent-grade-eight-head/replay.py"))
t,h=m["t"],m["h"]
v,w=symbols("v w")
J,K=m["J"],m["K"]
T5=m["T5"]
R=[m[k] for k in ("R0","R1","R2")]
xs=[m["F"].to_sympy(u) for u in m["X"][:5]]
hs=[m["F"].to_sympy(u) for u in m["H"][:5]]
C5=prod(t-x for x in xs)
c=C5.subs(t,v)
tail=t**5-C5
L=[interpolate([(x,x**j*u) for x,u in zip(xs,hs)],t).expand() for j in range(3)]
ell=[v**j*h-u.subs(t,v) for j,u in enumerate(L)]
E=[J(L[j],v)+h*(K(L[j])-R[j]).subs(t,v) for j in range(2)]
res=Poly(E[1]*ell[0]-E[0]*ell[1],h,v).as_expr()
U=Poly((J(tail,v)+h*(K(tail)-T5).subs(t,v)-v**6/6)*ell[0]-E[0]*c,h,v).as_expr()
V=Poly((J(L[2],v)+h*(K(L[2])-R[2]).subs(t,v))*ell[0]-E[0]*ell[2],h,v).as_expr()
K5=lambda p:K(p)+Poly(p,t).nth(5)*T5
A=[c*(K5(u)-r).subs(t,w)+lam*K5(C5).subs(t,w) for u,r,lam in zip(L,R,ell)]
B=[U*lam-(c*V if j==2 else 0) for j,lam in enumerate(ell)]
C=[c*J(u,w)+lam*J(C5,w) for u,lam in zip(L,ell)]
Lw=[c*u.subs(t,w)+lam*C5.subs(t,w) for u,lam in zip(L,ell)]
W=[c*w**j for j in range(3)]

def det(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])

def hpoly(p):
    return Poly(p,h,domain=QQ.poly_ring(v,w))
q=hpoly(res)
assert q.degree()==2
assert hpoly(det(A,B,C)).prem(q).is_zero
assert hpoly(det(W,B,C)-det(A,B,Lw)).prem(q).is_zero
print("The separated seventh determinant has identically zero constant and linear self terms on the whole actual sixth quadratic.")

h0=Q(133,15)-3*sqrt(241)/5
d2=Poly(-det(W,B,Lw),w,domain=QQ.poly_ring(v,h))
lambda6=Poly(C5.subs(t,w)*(w-v),w,domain=QQ.poly_ring(v,h))
q2,r2=d2.div(lambda6)
assert q2.degree()==0 and r2.is_zero
f2=q2.nth(0)
special={v:Q(4),h:h0}
K0=QQ.algebraic_field(sqrt(241))
assert all(K0.from_sympy(p.subs(special))!=K0.zero for p in (q.LC(),c,ell[0],U,V,f2))
assert K0.from_sympy(res.subs(special))==K0.zero
assert K0.from_sympy(res.diff(h).subs(special))!=K0.zero
print("The exact quadratic-self coefficient is a scalar times the six physical clock hull; its original v=4 specialization and every true local guard are live.")

# Clear the passive seventh height pivot without dividing by the actual
# sixth U: in alpha times the second numerator, the same U cancels.
Delta=A[0]*B[1]-A[1]*B[0]
Hnum=-C[0]*B[1]+C[1]*B[0]
Unum0=-A[0]*C[1]+A[1]*C[0]
domain=QQ.poly_ring(v,h)
assert Poly(Delta,w,domain=domain).degree()<=2
assert Poly(Hnum,w,domain=domain).degree()<=5
Qmod=[]
Nmod=[]
Rmod=[]
for k in range(1,7):
    g=interpolate([(x,-x**k/a) for x,a in zip(xs[1:],hs[1:])],t)
    n=(v**k+h*g.subs(t,v))*ell[0]
    qk=Poly(w**k*Delta+g.subs(t,w)*Hnum-n*Unum0,w,domain=domain)
    zz,rr=qk.div(lambda6)
    assert zz.degree()<=2 and hpoly(rr.as_expr()).prem(q).is_zero
    Qmod.append(g)
    Nmod.append(n)
    Rmod.append(zz.as_expr())
print("All six actual moving-kernel residuals divide by the full six-clock hull, leaving exact quadratics without division by U.")
