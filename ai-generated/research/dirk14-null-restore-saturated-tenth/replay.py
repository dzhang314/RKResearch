#!/usr/bin/env python3
"""True scalar-height tenth compatibility via a saturated linear remainder."""
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path

R=Path(__file__).resolve().parents[1]
p=R/"dirk14-null-restore-inverse-ninth-joint"
m=p/"SHA256SUMS"
assert sha256(m.read_bytes()).hexdigest()=="980f963953e7f1512b950129b1abd02544b53274b064eb5b50e08cacf4f768b1"
for l in m.read_text().splitlines():
    h,f=l.split(maxsplit=1)
    assert sha256((p/f).read_bytes()).hexdigest()==h
sp=spec_from_file_location("paid_regular_ninth",p/"replay.py")
a=module_from_spec(sp);sp.loader.exec_module(a)
B,P,X,Z,I,J,hull,nz,solve,fit=[getattr(a,k)for k in ("B","AP","X","Z","I","J","hull","nz","solve","fit")]

def proof():
    H=a.proof()
    T=H.T
    e=nz(T.eta.v)
    x9=T.t.v*e
    E6=hull(H.xp[:6])
    M=X*hull([t.v for t in T.H.nodes])
    v=lambda q:P([z.v for z in q.c])
    p=v(T.H.p6)
    n=nz(p[6])
    m0=(p[5]-n*M[6])/n
    d=X-m0
    f=n*M-d*p
    assert 0 in f[6] and 0 in f[7]
    f=P([f[j]for j in range(6)])
    C=v(T.H.R)-m0*v(T.H.Q)+3*T.H.h.v*(1-m0)+T.H.la.v*f[3]+v(T.H.P)*f[4]+v(T.H.C)*f[5]
    J2f=J(J(f))
    L=fit([t.v for t in T.H.nodes],[J(-d*f)(t.v)/nz(p(t.v))for t in T.H.nodes])
    R0=L-d*C
    scale=lambda p:P([p[j]/e**j for j in range(p.degree()+1)])
    c1,c2=H.L3[1],H.L3[2]
    dd=P([H.lam(X**2+c2*X+c1),H.lam(X+c2),H.lam(P([I]))])*(I/nz(H.receiver))
    proj=scale(R0)+(L[5]/e**5)*E6*dd
    O=hull(H.sites)
    DD=P([sum((O[j]/(j-i)for j in range(i+1,14)),Z)for i in range(13)])
    N=X*T.U.v*proj-DD*scale(J2f)
    S=X*E6*(X-x9)
    q,r=divmod(N,S)
    assert all(0 in v for v in r)
    K2=hull(H.spare)
    ell=q%K2
    assert len(ell)==2
    A0,A1=ell[0],nz(ell[1])
    res=nz(A0**2-K2[1]*A0*A1+K2[0]*A1**2)

    oldB=hull([I,T.b.v])
    phi=oldB*(X-T.x.v)
    pair=solve([[J(phi*X**(j+k))(I)for j in range(1,6)]for k in range(5)],
                [-J(phi*X**(6+k))(I)for k in range(5)])
    pv=P([Z,*pair,I])
    uv=fit([t.v for t in T.H.nodes],[pv(e*t.v)/nz(h.v)for t,h in zip(T.H.nodes,T.H.height)])
    assert 0 in uv[4] and 0 in uv[5] and B("-.368")<uv[3]<B("-.366")
    rho=nz((T.h.v-p(T.t.v))/nz(M(T.t.v)))
    assert 0 in d(T.t.v)*rho+n
    tests=[]
    for b in H.spare:
        y=b/e
        h=b*T.U.v/nz(DD(b))
        guard=nz(d(y)*(h-p(y))/nz(M(y))+n)
        val=nz(ell(b))
        assert 0 in S(b)*val-N(b)
        tests.append((1 if guard>0 else -1,1 if val>0 else -1))
    assert B("-2.25e-6")<A0<B("-2.24e-6") and B("9.91e-6")<A1<B("9.93e-6")
    assert B("-5.05e-13")<res<B("-5.02e-13") and tests==[(-1,-1),(-1,1)]
    print("Live quotient q3 and both true E1 pivots; both saturated spare evaluations strictly nonzero.")
    print("Linear tenth remainder in the stated coefficient boxes; its monic quadratic resultant is in (-5.05e-13,-5.02e-13).")

if __name__=="__main__":
    proof()
