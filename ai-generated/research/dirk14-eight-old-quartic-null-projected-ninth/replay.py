#!/usr/bin/env python3
"""True three high ninth targets on the negative-scale quartic fold."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

from flint import arb_poly as Poly
from sympy import Poly as QPoly, Rational as Q, integrate, expand, jacobi, symbols

BASE=Path(__file__).resolve().parents[1]
eight=BASE/"dirk14-eight-old-quartic-null-scalar-eight"
pin=eight/"SHA256SUMS"
assert sha256(pin.read_bytes()).hexdigest()=="6cafc05de5c4ba7d431e08c61d21a87e0d34fcae9465c0d270f67235eadb9295"
for row in pin.read_text().splitlines():
    h,p=row.split(maxsplit=1)
    assert sha256((eight/p).read_bytes()).hexdigest()==h
spec=spec_from_file_location("actual_eight",eight/"replay.py")
A=module_from_spec(spec)
spec.loader.exec_module(A)
b,nz,dot,sign,sep,hull=A.b,A.nz,A.dot,A.sign,A.sep,A.hull
Z,O,X=A.Z,A.O,A.X
J=lambda p:p.integral()
T=A.M

def tighten(f,orig_z,orig_eta,orig_fill):
    def qeval(q):
        h=T.moving(b(q))
        P,A0=f.scalar(h)
        e=A.old.root(P,*A.ET,75)
        a,L,s,E=f.attach(h,e,A0)
        t=A.old.root(L,*A.FT[2],62)
        return f.gate(h,e,a,L,E,t)[0]
    l,r=map(Q,A.ZT)
    for _ in range(145):
        q=(l+r)/2
        sg=sign(qeval(q))
        assert sg
        if sg<0:l=q
        else:r=q
    assert sign(qeval(l))==-1 and sign(qeval(r))==1
    z=b(l).union(b(r))
    assert orig_z.lower()<z.lower() and z.upper()<orig_z.upper()
    hm,hh=T.moving(z.mid()),T.moving(z)
    P,A0=f.scalar(hh)
    Pm,A0m=f.scalar(hm)
    em=A.old.root(Pm,*A.ET,74)
    e=A.nutube(P,em,A.ET,"1e-32")
    assert orig_eta.lower()<e.lower() and e.upper()<orig_eta.upper()
    al,L,s,E=f.attach(hh,e,A0)
    alm,Lm,sm,Em=f.attach(hm,em,A0m)
    fill=[A.nutube(L,A.old.root(Lm,*I,60),I,"1e-27") for I in A.FT]
    for v,w in zip(fill,orig_fill):
        assert w.lower()<v.lower() and v.upper()<w.upper()
    for q in (l,r):
        h0=T.moving(b(q))
        P0,B0=f.scalar(h0)
        e0=A.old.root(P0,*A.ET,75)
        al0,L0,s0,E0=f.attach(h0,e0,B0)
        t0=A.old.root(L0,*A.FT[2],62)
        assert e.lower()<e0.lower() and e0.upper()<e.upper()
        assert fill[2].lower()<t0.lower() and t0.upper()<fill[2].upper()
    d8,V0,E0,v,y=f.gate(hh,e,al,L,E,fill[2])
    assert 0 in d8
    d=nz(V0/nz(E0))
    vals=[y**j for j in range(6)]+[Z]
    targs=hh.target(y,Z,v)[:7]
    row=T.solve(hh.feat[:7],[u-d*w for u,w in zip(targs,vals)])+[d]
    counts=[y**j for j in range(6)]+[Z,v,y*v]
    assert all(0 in dot(row,list(x)+[w])-t for x,w,t in zip(hh.feat,counts,hh.target(y,Z,v)))
    _,af,ax,bx,*_=f.data
    xs=[Z,*s,*fill,ax,bx,O]
    sep(xs)
    heights=[Z]+[nz(xs[i]*e**3*al/nz(A.moment(hull(xs[:i]+xs[i+1:])))) for i in range(1,11)]
    assert 0 in heights[8]-v
    return hh,e,fill,s,xs,heights,row,y,v

def projected():
    f,h,z,eta,alpha,fill,site,xs,mass,hh,a8,y8,h8,err=A.certify()
    h,eta,fill,site,xs,hh,a8,y8,h8=tighten(f,z,eta,fill)
    s,a,ax,bx,*_=f.data
    phi=hull([O,ax,bx])
    # Two old primitive feet, read equivalently from the exact Jacobi orientation.
    v=symbols("v")
    gg=QPoly(jacobi(6,1,1,2*v-1),v).monic()
    G=Poly([b(gg.nth(i)) for i in range(7)])
    rho=nz(a*G(a*s)/nz(G(s)))
    aa=symbols("a")
    JJ=integrate((v*(v-1)*(v-aa))**2/6,v)
    assert expand(JJ.subs(v,1)-(7*aa**2-7*aa+2)/1260)==0
    assert expand(JJ.subs(v,aa)-aa**5*(2*aa**2-7*aa+7)/1260)==0
    assert 0 in rho-a**5*(2*a*a-7*a+7)/nz(7*a*a-7*a+2)
    assert 0<rho<a<1 and 1<ax<bx
    def lam(q):
        k=J(phi*q)
        return (1-rho)*(k(ax)-k(O))-rho*(k(bx)-k(ax))
    assert lam(Poly([O]))>0
    assert 0 in lam(phi.derivative()) and 0 in lam(phi+2*X*phi.derivative())
    Y=h.Y+[y8]
    g=h.G+[Z]
    H=h.H+[h8]
    aa=h.rows+[a8]
    hfeat=[H,[t*u for t,u in zip(Y,H)]]
    assert [len(r) for r in aa]==list(range(1,9))
    ys=[u*eta for u in Y]
    proper=[3,2,4,5,6,7]
    known=[ys[j] for j in proper]
    for t,u in zip(known,[*site,fill[2]]):assert 0 in t-u
    rest=[fill[i] for i in (0,1,3)]
    E6=hull(known)
    L3=hull(rest)
    sep(known+rest+[Z,ax,O,bx])
    assert all(t<1 for t in rest)
    bot=nz(lam(L3));assert bot>0
    R2=[lam(hull([u for j,u in enumerate(rest) if j!=i]))/bot for i in range(3)]
    assert all(t>0 for t in R2)
    # Independent interpolation proof for all 4 monomials in the functional identity.
    for j in range(4):
        assert 0 in (O if j==3 else Z)+dot(R2,[t**j/nz(L3.derivative()(t)) for t in rest])-lam(X**j)/bot
    x6=[t**6 for t in Y]
    u2=[t*t*v for t,v in zip(Y,H)]
    u3=[t*t*t*v for t,v in zip(Y,H)]
    high=[[
        (dot(aa[j],x6)-Y[j]**7/7-b("15/7")*g[j])/nz(H[j]),
        dot(aa[j],u2)/nz(H[j]),
        dot(aa[j],u3)/nz(H[j]),
    ] for j in proper]
    for j in (0,1):
        assert H[j]==Z
        assert 0 in dot(aa[j],x6)-Y[j]**7/7-b("15/7")*g[j]
        assert 0 in dot(aa[j],u2) and 0 in dot(aa[j],u3)
    P=[T.fit(known,list(rr)) for rr in zip(*high)]
    print("Positive exterior Jacobi functional; all three exact projected receiver corrections positive.")
    feat=[T.powers(Y,j) for j in range(6)]+[g]+hfeat
    boxes=[
        (("12.9","13.1"),("28.0","28.3"),("112.4","112.8")),
        (("-1.04","-1.02"),("-2.26","-2.24"),("-9.03","-8.98")),
        (("-.074","-.072"),("-.149","-.146"),("-.598","-.594")),
    ]
    actual=[]
    for i,n in enumerate((6,7,9)):
        t=xs[n]
        assert 0 in t-rest[i]
        y=t/nz(eta)
        v=nz(hh[n])
        inf=[y**j for j in range(6)]+[Z,v,y*v]
        FF=[list(q)+[r] for q,r in zip(feat,inf)]
        rhs=h.target(y,Z,v)
        row=T.solve(FF,rhs)
        assert len(row)==9
        assert all(0 in dot(row,q)-r for q,r in zip(FF,rhs))
        want=[c(t)+c[5]*E6(t)*R2[i] for c in P]
        got=[(dot(row,x6+[y**6])-y**7/7)/v,
             dot(row,u2+[y*y*v])/v,
             dot(row,u3+[y*y*y*v])/v]
        res=[nv-rv for nv,rv in zip(got,want)]
        actual.append(res)
        assert all(b(l)<r<b(u) for r,(l,u) in zip(res,boxes[i]))
        print("Original filler", (1,2,4)[i],"strict three true ninth-high brackets:", boxes[i])
    return actual

if __name__=="__main__":
    projected()
