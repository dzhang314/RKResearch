"""Exact rational local F11 alignment: four bad locations, two modes."""
from hashlib import sha256
from os import environ
from pathlib import Path
import sys
import sympy as S
here=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",here.parent))
base=R/"erk12-f11-real-dense-six-three-contacts"
m=(base/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()==(here/"prior.sha256").read_text().strip()
for line in m.decode().splitlines():
    h,n=line.split()
    assert sha256((base/n).read_bytes()).hexdigest()==h
sys.path.insert(0,str(base))
import model as md
X=S.Symbol("X")

def read_rf(a,t):
    t=S.Rational(t)
    if a==0:return S.Integer(0)
    p=a.numer.as_expr(); q=a.denom.as_expr()
    return S.cancel(p.subs(md.T,t)/q.subs(md.T,t))

def rpq(p,t,n):
    return [read_rf(p.get((i,),md.F.zero),t)for i in range(n)]

def ev(p,x):
    return sum(u*x**i for i,u in enumerate(p))

def J(p,x):
    return sum(u*x**(i+1)/(i+1)for i,u in enumerate(p))

def poly(p):
    return sum(u*X**i for i,u in enumerate(p))

t0=S.Rational(83,40); x0=S.Rational(6,5); y0=S.Rational(89,100)

def setup(theta=t0,x=x0,y=y0):
    sigma=read_rf(md.sigma,theta)
    H=[rpq(f,theta,6)for f in (md.HA,md.HB)]
    ha,hb=H
    xa,xb,ya,yb=ev(ha,x),ev(hb,x),ev(ha,y),ev(hb,y)
    den=xa*yb-xb*ya
    assert den
    hx=[(a*yb-b*ya)/den for a,b in zip(ha,hb)]
    hy=[(xa*b-xb*a)/den for a,b in zip(ha,hb)]
    sites=[S.Integer(1),sigma,x,y]
    M=[[J(f,s)for f in (hx,hy)]for s in sites]
    nu=[S.det(S.Matrix([M[(i+1)%3],M[(i+2)%3]]))for i in range(3)]
    assert all(nu)
    jac=[S.Poly(S.jacobi(j,1,1,2*X-1),X).monic()for j in (4,5,6)]
    M0=S.Poly(sum(v*s*jac[1].as_expr().subs(X,X*s)for v,s in zip(nu,sites)),X)
    assert M0.degree()==5
    return M0,sites,M,hx,hy,jac
