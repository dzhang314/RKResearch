#!/usr/bin/env python3
"""Independent rational Jacobi identities and actual tied scalar reconstruction."""
from fractions import Fraction as Q
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
import sys
from flint import arb as B,arb_poly as P
from sympy import Poly,prod,symbols
from inverse import G,norm,moments,scalar_sums,invert

R=Path(__file__).resolve().parents[1]
d=R/"dirk14-null-restore-fifth-delay-opposite-moved-ingress"
p=d/"SHA256SUMS"
assert sha256(p.read_bytes()).hexdigest()=="5ff4b9df33f1d66b5063ae18a7be2e0b87fafdd23a6354e0db1a649de2ffbbaf"
for l in p.read_text().splitlines():
    h,f=l.split(maxsplit=1)
    assert sha256((d/f).read_bytes()).hexdigest()==h
sp=spec_from_file_location("exact_scalar_anchor",d/"replay.py")
old=module_from_spec(sp);sp.loader.exec_module(old)

X,U,V=symbols("X U V")
def pc(x,c):return sum(a*x**j for j,a in enumerate(c))
def JR(p):
    t=Poly(p,X)
    return sum(Q(t.nth(j))/(j+1)for j in range(t.degree()+1))
def orientation():
    g=G(6)
    first=U**4*(7*V**2-7*U*V+2*U**2)*pc(V,g)
    last=V**4*(2*V**2-7*U*V+7*U**2)*pc(U,g)
    F=Poly(first-last,U,V)
    Q0=F.exquo(Poly(U-V,U,V))
    assert Q0.total_degree()==11
    assert Q0==Poly(Q0.as_expr().xreplace({U:V,V:U}),U,V)
    return Q0

def exact():
    for i in range(8):
        a=pc(X,G(i))
        assert Poly(a,X).LC()==1
        for j in range(8):
            assert JR(X*(1-X)*a*pc(X,G(j)))==(norm(j) if j==i else 0)
    orientation()
    print("Exact Jacobi pairings through degree seven and symmetric cleared two-clock orientation of degree eleven.")
    labels=list(map(Q,(0,1)))+[Q(i,12)for i in range(1,12)]
    H=lambda xs:prod(X-v for v in xs)
    omega=H(labels)
    assert JR(omega)==0
    num=[JR(H(labels[:k]+labels[k+1:]))for k in range(13)]
    weights=[v/H(labels[:k]+labels[k+1:]).subs(X,labels[k])for k,v in enumerate(num)]
    assert all(weights)
    assert all(sum(b*x**j for b,x in zip(weights,labels))==Q(1,j+1)for j in range(14))
    discharge=Q(2,19)
    for n,eta in ((6,Q(3,2)),(7,Q(-2,3))):
        d=11-n
        phys=labels[2:n+2]
        y=[x/eta for x in phys]
        h=[x*discharge/m for x,m in zip(phys,num[2:n+2])]
        S=scalar_sums(moments(y,h),eta)
        assert S[d] and all(v==0 for v in S[d+1:])
        beta,coef=invert(S,d)
        assert beta*eta**(n-2)==discharge
        K=pc(X,coef)
        assert Poly(K,X)==Poly(H(labels[n+2:]),X)
        for j in range(n+1):
            assert JR(X*(X-1)*K*X**j)==beta*eta**j*moments(y,h)[j]
        print("Exact inverse recovery of scalar hull, cofactor and all",n+1,"moments with",n,"prescribed proper sites.")

def bound():
    H,fill,allx,mass=old.proof()
    estate=H.eta.v
    m=moments([u.v for u in H.head.nodes],[h.v for h in H.head.height])
    cast=lambda x:B(str(x))
    S=scalar_sums(m,estate,cast)
    assert 0 not in S[5] and 0 in S[6]
    beta,K=invert(S,5,cast)
    dz=beta*estate**4-H.U.v
    assert 0 in dz and abs(dz)<B("1e-15")
    h=P.from_roots([H.ax.v,H.xb.v,*fill])
    assert all(0 in (q-h[k]) and abs(q-h[k])<B("1e-11")for k,q in enumerate(K))
    assert all(abs(x-y)>B(".012")for i,x in enumerate([H.ax.v,H.xb.v,*fill])
               for y in [H.ax.v,H.xb.v,*fill][:i])
    u,v=1-H.xb.v,1-H.ax.v
    assert 0 not in u*v*(u-v)
    den=7*v*v-7*u*v+2*u*u
    assert 0 not in den
    g=lambda x:sum((cast(c)*x**j for j,c in enumerate(G(6))),B(0))
    assert 0 not in g(u)*g(v) and 0 in u**4*den*g(v)-v**4*(2*v*v-7*u*v+7*u*u)*g(u)
    print("Actual second scalar/eight root recovered by inverse K5, with live amplitude, distinct five roots and original old orientation.")
if __name__=="__main__":
    exact()
    bound()
