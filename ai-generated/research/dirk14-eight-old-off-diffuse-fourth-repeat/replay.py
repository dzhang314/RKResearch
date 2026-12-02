#!/usr/bin/env python3
"""Literal first-six diffuse reverse rows with an unequal fourth-clock return."""
from functools import lru_cache
from math import prod
from sympy import Poly, QQ, Rational as Q, expand, jacobi, symbols
from flint import arb as A, arb_poly, ctx
ctx.dps=150

X=symbols("X")
P=lambda p:Poly(p,X,domain=QQ)
I=lambda f,x:P(f).integrate().as_expr().subs(X,x)
cf=lambda p,i:P(p).nth(i)
card=lambda xs:[prod((X-b)/(x-b) for b in xs if b!=x).expand() for x in xs]
def ip(xs,ys):
    return expand(sum(v*p for v,p in zip(ys,card(xs))))
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def prefix(r,w,amp=Q(2)):
    a=1/(1-5/w+5/w**2);b=-5*a/w;c=5*a/w**2
    H=(a*X+b*X**2+c*X**3)/6
    h=lambda x:H.subs(X,x)
    assert h(r) and h(Q(1))==Q(1,6)
    g1=-6*I(H,1);g=(-I(H,r)/h(r)-g1)/(r-1);f=g1-g;F=f+g*X
    k=c*(Q(1,4)+g)/6
    assert k
    z=-a*f/(6*k*r)
    ns=[Q(0),Q(1),r,z,w]
    assert len(set(ns))==5
    C=X*(X-1)*(X-r)*(X-z)
    assert expand(I(H,X)+H*F-k*C)==0
    assert w==a*b/(b*b-6*a*c)
    assert F.subs(X,w)
    th=-k/F.subs(X,w);L=H+th*C
    hh=[Q(0),Q(1,6),h(r),h(z),L.subs(X,w)]
    assert all(hh[1:])
    R=[[Q(0)], [Q(1,2)]*2]
    def row(i,ps):
        q=ns[i]
        return [I(u,q)+hh[i]*sum(cf(u,j)*v for j,v in ps) for u in card(ns[:i+1])]
    powers=lambda k:[u**k for u in ns]
    def scalar(i,j):
        return (dot(R[i],powers(j))-ns[i]**(j+1)/(j+1))/hh[i]
    def mark(i,j):
        return dot(R[i],[x*y for x,y in zip(powers(j),hh)])/hh[i]
    R.append(row(2,[(2,1)]))
    T3=ip(ns[1:3],[scalar(i,3) for i in (1,2)])
    R0=ip(ns[1:3],[mark(i,0) for i in (1,2)])
    R.append(row(3,[(2,1),(3,T3.subs(X,z))]))
    assert mark(3,0)==R0.subs(X,z)
    T4=ip(ns[1:4],[scalar(i,4) for i in (1,2,3)])
    R1=ip(ns[1:4],[mark(i,1) for i in (1,2,3)])
    R.append(row(4,[(2,1),(3,T3.subs(X,w)),(4,T4.subs(X,w))]))
    assert mark(4,0)==R0.subs(X,w) and mark(4,1)==R1.subs(X,w)
    T5=ip(ns[1:5],[scalar(i,5) for i in (1,2,3,4)])
    R2=ip(ns[1:5],[mark(i,2) for i in (1,2,3,4)])
    assert I((X-w)*C,w)==0
    J2L=I(I(L,X),w)
    L1=X*H+th*w*C
    assert J2L==I(I(L1,X),w)==0
    # Pure quadrature; split the repeated column using the actual two heights.
    assert amp!=1 and amp!=0
    q=[I(p,w) for p in card(ns)]+[0]
    hh=hh+[amp*hh[4]];ns=ns+[w]
    delta=-dot(q,hh)/(hh[5]-hh[4])
    q[4]-=delta;q[5]+=delta
    assert all(dot(q,[x**j for x in ns])==w**(j+1)/(j+1) for j in range(6))
    assert all(dot(q,[x**j*y for x,y in zip(ns,hh)])==0 for j in range(3))
    R.append([amp*x+(1-amp)*y for x,y in zip(R[4]+[0],q)])
    tt=[0,0,1,T3,T4,T5];rr=[R0,R1,R2]
    for i,Lr in enumerate(R):
        assert len(Lr)==i+1
        for j in range(6):
            assert dot(Lr,[u**j for u in ns])==ns[i]**(j+1)/(j+1)+hh[i]*P(tt[j]).eval(ns[i])
        for j in range(3):
            assert dot(Lr,[u**j*v for u,v in zip(ns,hh)])==hh[i]*P(rr[j]).eval(ns[i])
    return ns,hh,R,tt,rr

def scalar(ns,hh):
    from hashlib import sha256
    import json
    from pathlib import Path
    old=Path(__file__).resolve().parents[1]/"dirk13-two-free-copy-eight-bank"
    manifest=(old/"SHA256SUMS").read_bytes()
    assert sha256(manifest).hexdigest()=="c1af631fc070c8e10242c6934f521d24bc098f97835e4e963e856ff2746069fb"
    for line in manifest.decode().splitlines():
        h,f=line.split(maxsplit=1)
        assert sha256((old/f).read_bytes()).hexdigest()==h
    s=Q(1,5)
    ps=[s*y for y in ns[1:5]]
    ph=hh[1:4]+[(hh[4]+hh[5])/2]
    ell=[x/(h*prod(x-y for y in ps if y!=x)) for x,h in zip(ps,ph)]
    JJ=[P(jacobi(j,1,1,2*X-1)) for j in range(9)]
    norm=lambda j:Q(j+1,(2*j+3)*(j+2))
    rhs=lambda f:dot(ell,[f.eval(x) for x in ps])
    T=sum(JJ[j]*(rhs(JJ[j])/norm(j)) for j in range(4))+10**9*JJ[8]
    assert T.degree()==8
    for j in range(4):
        assert I((X*(1-X)*X**j*T.as_expr()).expand(),1)==rhs(P(X**j))
    gamma=T.LC()
    br=T.intervals(eps=Q(1,10**105))
    assert len(br)==8 and all(0<l<r<1 and m==1 for (l,r),m in br)
    ab=lambda x:A(str(x))
    cuts=[ab((l+r)/2)+A(0,ab((r-l)/2).upper()) for (l,r),_ in br]
    assert all(cuts[i]<cuts[i+1] for i in range(7))
    Z,O=A(0),A(1)
    nz=lambda x:x if 0 not in x else (_ for _ in ()).throw(ValueError(x))
    node=[Z,*map(ab,ps),*cuts[:6],O,*cuts[6:]]
    assert len(node)==14
    for i,x in enumerate(node):
        for y in node[:i]:nz(x-y)
    mom=[arb_poly.from_roots([y for j,y in enumerate(node) if j!=i]).integral()(O)
         for i in range(len(node))]
    weights=[nz(m/prod((nz(x-y) for j,y in enumerate(node) if j!=i),start=O))
             for i,(x,m) in enumerate(zip(node,mom))]
    bd=lambda u,v:sum((x*y for x,y in zip(u,v)),Z)
    for j in range(14):
        assert 0 in bd(weights,[x**j for x in node])-O/(j+1)
    H=[Z]+[nz(-x/(ab(gamma)*nz(m))) for x,m in zip(node[1:11],mom[1:11])]
    for u,v in zip(H[1:5],ph):
        assert 0 in u-ab(v)
    # No physical value is pooled in the 54 local reads. Here use only the exact
    # scalar identity, with equal individual signed weights at the true repeat.
    wfirst=[weights[i] if i!=4 else weights[i]/2 for i in (0,1,2,3,4,4)]
    assert all(0 not in w for w in wfirst)
    for j in range(9):
        B0=[(x-1)*(x-cuts[6])*(x-cuts[7]) for x in node[:11]]
        assert 0 in bd(H,[w*b*x**j for x,w,b in zip(node,weights,B0)])
    a,b=1-cuts[6],1-cuts[7]
    ratio=b/nz(a)
    bank=json.loads((old/"generic-eight.json").read_text())
    ar=lambda p:arb_poly(p)(ratio)
    for key in ("A","D"):
        for row in bank[key]:
            for _,den in row:nz(ar(den))
    for _,den in bank["c"]:nz(ar(den))
    print("Exact degree-eight rational density, eight simple real filler roots, and the actual old-bank guards.")
    print("Exact 14-site scalar degree thirteen, live individual shares, and the diffuse cofactor through BP8.")

def main():
    ns,hh,R,_,_=prefix(Q(3,2),Q(2))
    assert ns==[0,1,Q(3,2),Q(1,2),2,2]
    assert hh==[0,Q(1,6),-Q(1,16),-Q(1,48),Q(2,21),Q(4,21)]
    print("54 original reads on six physical reverse rows; the two fourth-clock rows have unequal true heights.")
    scalar(ns,hh)

if __name__=="__main__":
    main()
