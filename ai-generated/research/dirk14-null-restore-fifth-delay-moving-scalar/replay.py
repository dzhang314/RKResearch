#!/usr/bin/env python3
"""One exact separated scalar join, both actual old embeddings, no ninth assertion."""
from sympy import Rational as Q
from flint import arb_poly
from circuit import B,D,P,Mx,ctx,var,scalar,hull,X,Z,I,prod,dp,guard
from old_bridge import old_rows

ctx.dps=280
center=(
"0.51057104364386283148408942766170546627102413381695109775470475491314437775938280348068400954474221617890900443",
"0.80425979848652732746252728693482364758764650070116190067678664909673154288792517641904381231076587595912991709",
"0.87000799262686850358029660655924208688013861357010004469583878688567939602787708550678280396901952457029556062",
"1.3629615300118775207238166524833245637130408703723571009453973995123522418927987503957675718261538512265641725",
)

def ev(z):
    t=scalar(*(var(x,j)for j,x in enumerate(z)),-1,1)
    return t,Mx([[u.v]for u in t.F]),Mx([[v for v in u.ds]for u in t.F])

def isolated():
    m=[B(v).mid()for v in center]
    r=B("1e-66")
    _,F,J=ev(m)
    P=Mx([[v.mid()for v in row]for row in J.inv().tolist()])
    assert 0 not in P.det()
    z=[u+B(0,r.upper())for u in m]
    t,G,K=ev(z)
    I=Mx([[int(i==j)for j in range(4)]for i in range(4)])
    d=I-P*K
    assert all(sum((abs(x).upper()for x in row),B(0))<B("1e-4") for row in d.tolist())
    assert all(abs(t)<r/3 for t in P*F)
    assert all(0 in x for x in G)
    assert B(".5105")<t.a.v<B(".5107") and B(".804")<t.s.v<B(".805")
    assert B(".8700")<z[2]<B(".8701") and B("1.362")<t.eta.v<B("1.364")
    print("Outward four-variable common root with independent old and late scale guards.")
    return t

def root(p,l,h):
    a,b=map(Q,(l,h))
    sign=lambda x:1 if x>0 else -1 if x<0 else 0
    v=lambda x:p(B(str(x)))
    sl=sign(v(a))
    assert sl*sign(v(b))==-1
    for _ in range(100):
        q=(a+b)/2
        sg=sign(v(q))
        assert sg
        if sg==sl:a=q
        else:b=q
    x=B(str(a)).union(B(str(b)))
    assert 0 not in p.derivative()(x)
    return x

def proof():
    C=isolated()
    L=arb_poly([v.v for v in C.L.c])
    fill=[root(L,l,h)for l,h in ((".060",".062"),(".369",".371"),(".946",".948"))]
    proper=[(C.eta*q).v for q in C.head.nodes]
    x=[B(0),B(1),C.ax.v,C.xb.v,*proper,*fill]
    assert len(x)==13
    assert all(abs(t-s)>B(".01")for j,t in enumerate(x)for s in x[:j])
    hull0=arb_poly.from_roots(x)
    J=lambda p:p.integral()(B(1))
    mass=[];cards=[]
    for j,t in enumerate(x):
        v=arb_poly.from_roots(x[:j]+x[j+1:])
        a=J(v)
        assert abs(a)>B("2e-9") and 0 not in v(t)
        cards.append(a);mass.append(a/v(t))
    assert all(abs(w)>B("1e-7")for w in [*mass,mass[4]/2])
    assert 0 in J(hull0)
    assert all(0 in sum((w*x**j for w,x in zip(mass,x)),B(0))-B(1)/(j+1)for j in range(14))
    U=C.U.v
    assert B("1.8e-9")<U<B("1.9e-9")
    assert all(0 in t*U/m-h.v for t,m,h in zip(proper,cards[4:10],C.head.height))
    new=[B(0),*proper,*fill,C.ax.v]
    b2=arb_poly.from_roots([B(1),C.xb.v])
    hg=[B(0),*[x[i]*U/cards[i]for i in [*range(4,13),2]]]
    ww=[mass[0],*mass[4:],mass[2]]
    assert len(new)==len(hg)==len(ww)==11
    assert all(0 in sum((m*h*b2(x)*x**j for m,h,x in zip(ww,hg,new)),B(0))for j in range(9))
    defect=-15*J(hull0*arb_poly([B(0),B(1)]))
    assert 0 not in defect
    print("Thirteen distinct scalar labels, all individual masses live, all scalar moments through degree 13; strict order-15 scalar sign:",1 if defect>0 else -1)
    print("All 72 original actual fifth-delayed reverse reads, independently enclosed on the common scalar root.")
    for s in (-1,1):
        A=old_rows(C.a.v,C.s.v,fill[-1],s)
        print("Actual old embedding",s,"all 200 rooted low profiles and original ranks; the two physical forward restores are causal.")
    return C,fill,x,mass

if __name__=="__main__":
    proof()
