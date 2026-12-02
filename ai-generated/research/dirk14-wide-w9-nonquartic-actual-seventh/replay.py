#!/usr/bin/env python3
"""Exact-real nonquartic seventh, rebuilt on the literal original square."""
from pathlib import Path
from hashlib import sha256
from types import SimpleNamespace
import sys

R=Path(__file__).resolve().parents[1]
F=R/"dirk14-wide-w9-six-and-gates"
P=F/"SHA256SUMS"
assert sha256(P.read_bytes()).hexdigest()=="9eb585d930541619eeb6d9a2bcc27d14ffc544a02be6d5eedcf83823c7358437"
for ln in P.read_text().splitlines():
    h,f=ln.split(maxsplit=1)
    assert sha256((F/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(F))
from frame import B,Z,I,X,fit,hull,head,d,ctx,c,J,guard,sq,lins,powv,dp

ctx.dps=250
center=("-0.002287812898446400033096498669281759907159430546925332129831373381844658"
        "9044172305804147457041265494497213381325537625274911360436297594482433")

def branch(r,u,z,v,hz, sign=-1, choose=-1):
    K=head(r,u,z,hz,v,sign)
    Y=[Z,*K.Y[2:]]
    p=fit(Y,[Z,*K.h[2:]])
    M=hull(Y)
    L=lambda f:K.T(f)-6*f(I)
    V=K.Q-L(p)
    W=K.R-L(X*p)
    guard(p[4]);guard(V[2])
    D0=(J(p)-p*V).quo(M,True)
    D1=(J(X*p)-p*W).quo(M,True)
    th=(D1*V-D0*W).quo(X,True).cut(2)
    guard(th[2]);guard(th[1]*th[1]-4*th[2]*th[0])
    w=sq(th[2],th[1],th[0],choose)
    for y in K.Y:guard(w-y)
    e=D0(w)/V(w)
    H=p(w)+e*M(w)
    guard(e);guard(H);guard(V(w));guard(M(w))
    scalar_hull=J(M)(w)+H*L(M)(w)
    t=scalar_hull/M(w)
    U=(V*J(M)+J(p)*L(M)).quo(M,True).cut(3)
    assert 0 in (U(w)-t*V(w)).v
    return SimpleNamespace(K=K,p=p,M=M,L=L,V=V,W=W,D0=D0,D1=D1,U=U,
                           th=th,w=w,e=e,H=H,t=t,r=r,u=u,z=z,v=v,hz=hz)

def proof():
    r,u,z,v=map(d,("1/2","7/20","33/50","91/100"))
    m=B(center).mid()
    radius=B("1e-110").upper()
    at=branch(r,u,z,v,c.var(m,0))
    inv=(1/at.t.ds[0]).mid()
    assert 0 not in inv
    H=branch(r,u,z,v,c.var(m+B(0,radius),0))
    assert abs(1-inv*H.t.ds[0])<B("1e-4")
    assert abs(inv*at.t.v)<radius/3
    assert 0 in H.t.v
    assert B("-.002288")<H.hz.v<B("-.002287")
    assert B(".83917")<H.w.v<B(".83919")
    assert B("1.186")<H.e.v<B("1.187")
    assert B("17.43")<H.V[2].v<B("17.44")
    assert B("-.974")<H.th[2].v<B("-.973")
    assert B("-.000883")<H.H.v<B("-.000882")
    K=H.K
    YY,G,HH=K.Y+[H.w],K.G+[Z],K.h+[H.H]
    assert all(abs((y-x).v)>B(".07")for j,y in enumerate(YY)for x in YY[:j])
    assert all(abs(t.v)>B("6e-4")for t in HH[2:])
    A7=lins([powv(YY,j)for j in range(6)]+[G],K.tar(H.w,Z,H.H)[:7])
    assert 0 in (A7[-1]-H.t).v
    assert 0 in A7[-1].v and abs(A7[-1].v)<B("1e-75")
    rows=[*K.A,A7]
    assert [len(a)for a in rows]==list(range(1,8))
    features=[powv(YY,j)for j in range(6)]+[G]+[[y**j*h for y,h in zip(YY,HH)]for j in range(3)]
    for y,g,h,row in zip(YY,G,HH,rows):
        errs=[dp(row,f)-t for f,t in zip(features,K.tar(y,g,h))]
        assert len(errs)==10 and all(0 in x.v and abs(x.v)<B("1e-75")for x in errs)
    print("Outward common contact: exact zero scalar hull, live nonquartic coefficient in (1.186,1.187), and every true physical label gap >.07.")
    print("Literal seven-row causal replay checks all 70 original scalar and marked reads; seventh self is exactly zero. No scalar attachment or eighth.")
    return H
if __name__=="__main__":proof()
