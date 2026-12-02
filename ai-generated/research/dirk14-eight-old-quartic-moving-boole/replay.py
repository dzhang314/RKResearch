#!/usr/bin/env python3
"""Exact moving symmetric Boole head and actual nonpromoting quartic decoder."""
from functools import cache
from hashlib import sha256
from itertools import combinations_with_replacement, product
from math import prod
from pathlib import Path
import sys
from types import SimpleNamespace

from sympy import QQ, Poly as SP, Rational as Q, jacobi, sqrt, symbols
from sympy.polys.rings import ring

B=Path(__file__).resolve().parents[1]
for name,digest in (
    ("dirk14-seven-old-nonpromoting-double","a5c00e39224c35b5e95b4cb846f0fb805535a21e9c08ace507e08d3b719c9f20"),
    ("dirk14-nine-old-latest-clean-restore","aa7b8f666b9e1f9e8dedbb52aab77e2d35c5a66c94800c335c5238a91e6eaf3e"),
):
    p=B/name
    data=(p/"SHA256SUMS").read_bytes()
    assert sha256(data).hexdigest()==digest
    for line in data.decode().splitlines():
        h,f=line.split(maxsplit=1)
        assert sha256((p/f).read_bytes()).hexdigest()==h
sys.path.insert(0,str(B/"dirk14-seven-old-nonpromoting-double"))
from old import core, parts, rank

def mk(K):
    S,X=ring("x",K)
    o,i=K.zero,K.one
    q=lambda n,d=1:K(n)/K(d)
    cf=lambda f,k:f.get((k,),o)
    ev=lambda f,t:sum((v*(t**k if k else i) for (k,),v in f.items()),o)
    j=lambda f:S.from_dict({(k+1,):v/(k+1) for (k,),v in f.items()})
    dr=lambda f:S.from_dict({(k-1,):v*k for (k,),v in f.items() if k>0})
    dot=lambda w,a:sum((x*y for x,y in zip(w,a)),o)
    hull=lambda xs:prod((X-x for x in xs),start=S.one)
    def card(xs):
        return [hull(xs[:k]+xs[k+1:])/prod((x-y for l,y in enumerate(xs) if l!=k),start=i)
                for k,x in enumerate(xs)]
    def fit(xs,ys):
        return sum((v*g for v,g in zip(ys,card(xs))),S.zero)
    slv=lambda W,R:core.solved(W,R,bool,lambda _:0)
    return SimpleNamespace(S=S,X=X,o=o,i=i,q=q,cf=cf,ev=ev,j=j,dr=dr,dot=dot,
                           hull=hull,card=card,fit=fit,slv=slv)

def head(r,K):
    e=mk(K); S,X,o,i,q,ev,J,cf,dot=e.S,e.X,e.o,e.i,e.q,e.ev,e.j,e.cf,e.dot
    half=q(1,2)
    c=[o,r,half,i-r,i]
    assert len(set(c))==5
    G=X*X-X+q(1,5)
    k=r*r/(6*ev(G,r)); hp=k*X*G
    h=[ev(hp,x) for x in c[:4]]
    assert h[1]==r**3/6 and all(h[1:])
    B2=X*(X-1)
    P=(X-1)*hp
    M=e.hull(c)
    assert ev(J(M),i)==o and ev(J(P),i)==ev(J(X*P),i)==o
    delta=q(1,48)-(half-r)**2/4
    assert J(M)==B2**2*((X-half)**2/6+delta)
    assert J(P)==k*B2**2*(X-half)/5
    T=[S.zero,S.zero,S.one]
    rows=[[o],[r/2,r/2]]
    tg=lambda p,x:sum((cf(p,l)*ev(f,x) for l,f in enumerate(T)),o)
    def row(j):
        x=c[j]
        return [ev(J(p),x)+h[j]*tg(p,x) for p in e.card(c[:j+1])]
    def TP(k0):
        ys=[(dot(rows[j],[t**k0 for t in c])-c[j]**(k0+1)/(k0+1))/h[j]
             for j in range(1,k0)]
        return e.fit(c[1:k0],ys)
    def MP(k0):
        return e.fit(c[1:k0+3],
                   [dot(rows[j],[hv*(x**k0 if k0 else i) for x,hv in zip(c,h)])/h[j]
                    for j in range(1,k0+3)])
    rows.append(row(2))
    T.append(TP(3))
    R=[MP(0)]
    rows.append(row(3))
    assert dot(rows[3],h)==h[3]*ev(R[0],c[3])
    T.append(TP(4))
    R.append(MP(1))
    p0=10*r*r-10*r+i
    assert p0
    hd=r*r/(6*p0)
    assert hd
    aa=e.card(c)
    w=[ev(J(p),i) for p in aa]
    taps=[tg(p,i) for p in aa]
    # The ORIGINAL Ah equality is an identically perfect square in the dirty height.
    const=dot(w,h)
    linear=dot(taps,h)+w[4]-ev(R[0],i)
    lead=taps[4]
    assert lead==-p0*p0/(10*r**3*(r-i)) and lead
    assert linear==-2*lead*hd and const==lead*hd**2
    # The independent marked surplus at x=1 follows the same clock identity
    # as the third separated Ah; this replay tests its UNSQUARED equation.
    assert tg(P,i)==ev(R[1]-R[0],i)
    h.append(hd)
    rows.append(row(4))
    assert dot(rows[-1],h)==hd*ev(R[0],i)
    assert dot(rows[-1],[p*t for p,t in zip(h,c)])==hd*ev(R[1],i)
    a5=-dot(w[:4],h)/hd
    aa=w[:4]+[a5,w[4]-a5]
    c.append(i);h.append(o);rows.append(aa)
    assert [len(row) for row in rows]==list(range(1,7))
    for x,v,row in zip(c,h,rows):
        for j in range(5):
            assert dot(row,[(t**j if j else i) for t in c])==x**(j+1)/(j+1)+v*ev(T[j],x)
        for j in range(2):
            assert dot(row,[(t**j if j else i)*z for t,z in zip(c,h)])==v*ev(R[j],x)
    assert dot(aa,[t**5 for t in c])==q(1,6)
    assert dot(aa,[t*t*v for t,v in zip(c,h)])==o
    return SimpleNamespace(e=e,c=c,h=h,rows=rows,T=T,R=R,M=M,P=P,k=k,delta=delta,B2=B2)

def build(r,which=-1):
    ra=Q(r)
    d=sqrt(Q(1,8)-Q(3,2)*(Q(1,2)-ra)**2)
    assert d.is_positive and bool(d<Q(1,2))
    K=QQ.algebraic_field(d)
    j0=head(K.from_sympy(ra),K)
    e=j0.e; S,X,o,i,q,ev,J,cf,dot=e.S,e.X,e.o,e.i,e.q,e.ev,e.j,e.cf,e.dot
    a=q(1,2)-K.from_sympy(d)
    beta=5*K.from_sympy(d)/(3*j0.k)
    assert beta and a not in j0.c
    sig=j0.M+beta*j0.P
    F=J(sig)
    assert F==j0.B2**2*(X-a)**2/6
    hp,rem=divmod(sig,beta*(X-1))
    assert not rem and hp.degree()==4
    t=-i
    ht=ev(hp,t)
    E=(t-i)*ht-ev(j0.P,t)
    assert ht and E
    T,R=j0.T,j0.R
    tp=lambda p,x:sum((cf(p,k)*ev(g,x) for k,g in enumerate(T)),o)
    dd=(ht*ev(R[1]-R[0],t)-ev(J(j0.P),t)-ht*tp(j0.P,t))/E
    c,h,rows=j0.c[:],j0.h[:],j0.rows[:]
    ff=core.transpose(core.feat(c,h,4,0))
    row=e.slv(ff,[t**(k+1)/(k+1)+ht*ev(T[k],t)-dd*t**k for k in range(5)]
                    +[ht*(ev(R[0],t)-dd)])+[dd]
    c.append(t);h.append(ht);rows.append(row)
    assert dot(row,[v*x for v,x in zip(h,c)])==ht*ev(R[1],t)
    ods=(1,2,3,4,6)
    vl=[[c[j]**k for k in range(4)]+[h[j]] for j in ods]
    fcoef=e.slv(vl,[ev(F,c[j])/h[j] for j in ods])
    Q3=S.from_dense(list(reversed(fcoef[:4])))
    sfactor=e.hull([o,a,*c[1:4],t])
    U,rem=divmod(F-hp*(Q3+fcoef[4]*hp),sfactor)
    assert not rem and U.degree()==2
    cc,bb,aa=(cf(U,k) for k in range(3))
    dis=K.to_sympy(bb*bb-4*aa*cc)
    assert dis.is_positive
    zz=(-K.to_sympy(bb)+which*sqrt(dis))/(2*K.to_sympy(aa))
    if which<0:assert bool(Q(".14")<zz<Q(".17"))
    else:assert bool(Q(".76")<zz<Q(".80"))
    L=QQ.algebraic_field(d,zz)
    f=mk(L); W,x,O,I=f.S,f.X,f.o,f.i
    ec=f.ev
    cv=cache(lambda y:L.from_sympy(K.to_sympy(y)))
    lp=lambda p:W.from_dict({j:cv(v) for j,v in p.items()})
    sF,sig,F,hp=[lp(u) for u in (sfactor,sig,F,hp)]
    c,h=list(map(cv,c)),list(map(cv,h))
    rows=[list(map(cv,row)) for row in rows]
    T,R=list(map(lp,T)),list(map(lp,R))
    a,beta,z=cv(a),cv(beta),L.from_sympy(zz)
    assert not ec(lp(U),z) and ec(f.dr(lp(U)),z)
    assert z not in c+[a] and ec(sF,z)
    h.append(ec(hp,z));c.append(z)
    assert h[-1] and len(set(c))==7
    L1=f.slv([[c[j]**k for k in range(4)]+[h[j]] for j in ods],
             [f.dot(rows[j],[u*u*v for u,v in zip(c,h)])/h[j] for j in ods])
    g=W.from_dense(list(reversed(L1[:4])))
    vf=core.feat(c,h,4,2)
    rhs=[z**(k+1)/(k+1)+h[-1]*ec(T[k],z) for k in range(5)]
    rhs += [h[-1]*ec(m,z) for m in R]
    rhs += [h[-1]*(ec(g,z)+L1[4]*h[-1])]
    rows.append(f.slv(core.transpose(vf),rhs))
    assert rank(vf)==8 and rank(core.feat(c,h,5,1))==7
    D=core.transpose([f.slv(vf,[I if j==k else O for j in range(8)])[:5] for k in range(8)])
    dec=lambda vec:W.from_dense(list(reversed([f.dot(q,vec) for q in D])))
    sample=lambda p:[ec(p,y) for y in c]
    assert all(dec(sample(x**j))==x**j for j in range(5))
    assert all(dec([v*y**k for v,y in zip(h,c)])==W.zero for k in range(3))
    assert sample(sig)==[beta*(y-I)*u for y,u in zip(c,h)]
    assert sig==x**5-dec(sample(x**5)) and F==f.j(sig)
    for j in (0,5):
        assert all(ec(dec([I if k==l else O for l in range(8)]),c[j])==(I if j==k else O) for k in range(8))
        assert all(ec(f.j(dec([I if k==l else O for l in range(8)])),c[j])==(rows[j]+[O]*(7-j))[k] for k in range(8))
    for k,(y,v,u) in enumerate(zip(c,h,rows)):
        assert len(u)==k+1
        for l in range(5):
            assert f.dot(u,[t**l for t in c])==y**(l+1)/(l+1)+v*ec(T[l],y)
        for l in range(2):
            assert f.dot(u,[t**l*v0 for t,v0 in zip(c,h)])==v*ec(R[l],y)
        assert f.dot(u,[t*t*v0 for t,v0 in zip(c,h)])==v*(ec(g,y)+L1[4]*v)
    b=f.q(2)
    assert b not in c+[a] and not ec(sig,a) and not ec(F,a) and ec(sig,b) and ec(F,b)
    rr=[[f.q(1,10)],[f.q(1,7),ec(F,b)/ec(sig,b)]]
    cc=c+[a,b]
    A=rows[:]
    for y,nr in zip((a,b),rr):
        st=[y**(j+1)/(j+1)-f.dot(nr,[v**j for v in (a,b)]) for j in range(5)]
        row=[f.dot(st,col) for col in zip(*D)]+nr
        assert sum(row,O)==y and f.dot(nr,[ec(sig,v) for v in (a,b)])==ec(F,y)
        A.append(row)
    levels=[[]];gam=[];acts=[];vv=[[] for _ in range(9)];Z6=[];Z7=[];Z8=[]
    for m in range(1,9):
        levels.append([])
        for par in parts(m-1):
            it=[combinations_with_replacement(levels[k],par.count(k)) for k in sorted(set(par))]
            for qqs in product(*it):
                ls=[k for qq in qqs for k in qq]
                gm=m*prod(gam[k] for k in ls)
                p=x**(m-1)*f.q(m,gm)
                v=[prod((acts[k][i] for k in ls),start=I) for i in range(10)]
                err=[u-ec(p,y) for u,y in zip(v,cc)]
                zz=p-dec(v[:8])
                vv[m].append(err[:8])
                if m<=5:assert not zz
                if m<=7 or (m==8 and max(par,default=0)<=6):
                    assert not any(err[i] for i in (0,5,8,9)) and not zz.rem(x*(x-1))
                if m==6:Z6.append(zz)
                if m<=7:Z7.append(zz)
                if m<=8 and max(par,default=0)<=6:Z8.append(zz)
                levels[m].append(len(gam));gam.append(gm);acts.append([f.dot(row,v) for row in A])
    assert len(gam)==200
    pp=lambda t,n:rank([[f.cf(v,k) for k in range(n+1)] for v in t])
    hp=lambda j:[[v*y**k for y,v in zip(c,h)] for k in range(j+1)]
    assert rank(sum(vv[:6],[]))==rank(sum(vv[:6],[])+hp(1))==2
    assert rank(sum(vv[:7],[]))==rank(sum(vv[:7],[])+hp(2))==3
    assert rank(sum(vv[:8],[]))==rank(sum(vv[:8],[])+hp(3)+[[v*v for v in h]])==5
    assert pp(Z6,5)==pp(Z6+[sig],5)==1
    assert pp(Z7,6)==4 and pp(Z8,7)==6
    test=[sig,x*sig,F]
    assert pp(test,6)==3 and pp(Z7+test,6)==4 and all(not ec(v,a) for v in test)
    assert any(ec(v,a) for v in Z7)
    return SimpleNamespace(K=L,c=c,h=h,rows=rows,Dec=D,sig=sig,F=F,a=a,z=z,U=Z7,b=b)

def orientation(r):
    from flint import arb, arb_poly, ctx
    ctx.dps=180
    b=lambda t:arb(str(t))
    r=Q(r)
    d=Q(1,8)-Q(3,2)*(Q(1,2)-r)**2
    a=b("1/2")-b(d).sqrt()
    assert 0<a<1
    rho=a**5*(2*a*a-7*a+7)/(7*a*a-7*a+2)
    foot=rho/a
    assert a**6<foot<1
    q=symbols("X")
    J6=SP(jacobi(6,1,1,2*q-1),q).monic()
    G=arb_poly([b(J6.nth(i)) for i in range(7)])
    pol=G*foot-arb_poly([G[i]*a**i for i in range(7)])
    lo,hi=Q("-.30"),Q("-.23")
    sg=lambda v:1 if v>0 else -1 if v<0 else 0
    sl=sg(pol(b(lo)))
    assert sl*sg(pol(b(hi)))==-1
    for _ in range(285):
        u=(lo+hi)/2
        t=sg(pol(b(u)));assert t
        if t==sl:lo=u
        else:hi=u
    s=b(lo).union(b(hi))
    assert s<0 and 0 not in pol.derivative()(s)
    ax,bx=1-a*s,1-s
    assert 1<ax<bx and 0 not in G(s)
    phi=arb_poly.from_roots([b(1),ax,bx])
    def lam(p):
        J=(p*phi).integral()
        return (1-rho)*(J(ax)-J(b(1)))-rho*(J(bx)-J(ax))
    lam0=lam(arb_poly([b(1)]));assert lam0>0
    mean=lam(arb_poly([b(0),b(1)]))/lam0
    assert 1<mean<bx
    return a,s,ax,bx,rho,mean

if __name__=="__main__":
    K=QQ.frac_field("r");r=K.gens[0]
    head(r,K)
    print("Symbolic symmetric six-old rows: the original dirty Ah is an exact square, with the independent xh equation.")
    e=build(Q(249,1000))
    f=build(Q(249,1000),1)
    ra=Q(249,1000)
    aa=Q(1,2)-sqrt(Q(1,8)-Q(3,2)*(Q(1,2)-ra)**2)
    assert e.a==e.K.from_sympy(aa) and f.a==f.K.from_sympy(aa)
    assert (aa-(Q(1,2)-sqrt(2)/8)).is_positive
    g0=orientation(Q(1,4));g1=orientation(ra)
    assert g1[0]>g0[0] and g1[4]>g0[4] and 0 not in g1[5]-g0[5]
    print("Moved rational head r=249/1000, both genuine eighth embeddings: eight live decoder pivots and two causal forward restores.")
    print("Each moved embedding: all 200 exact original rooted profiles, F5/F6/F7 = 2/3/5, Z6/Z7/shallow Z8 = 1/4/6.")
    print("Actual three-dimensional projected old band, and a strictly changed double-null restore clock.")
    print("Both unique strict negative Jacobi scales, and the normalized positive receiver functional really changes.")
    print("Moved old restore a and negative s:", g1[0].str(13),g1[1].str(13))
