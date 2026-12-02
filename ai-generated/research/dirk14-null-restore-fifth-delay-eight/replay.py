#!/usr/bin/env python3
"""Exact five separate proper rows before a true repeat at physical reverse eight."""
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from math import prod
from pathlib import Path
from types import SimpleNamespace
from flint import arb,arb_poly,ctx
from sympy import Rational as Q

B=Path(__file__).resolve().parents[1]
p=B/"dirk14-null-restore-fourth-delay"
m=p/"SHA256SUMS"
assert sha256(m.read_bytes()).hexdigest()=="ebc3fe9d21bed22eb4171212e8adba1f05ac2d73db0ea42e5097b1ac36f0cd8b"
for ln in m.read_text().splitlines():
    h,f=ln.split(maxsplit=1)
    assert sha256((p/f).read_bytes()).hexdigest()==h
s=spec_from_file_location("separated_first_six",p/"replay.py")
A=module_from_spec(s);s.loader.exec_module(A)

def exact():
    d=A.exact()
    K=d.K; S=d.p0.ring; x=S.gens[0]
    Z,I=K.zero,K.one
    J,ev=d.J,d.ev
    mono=lambda p,k:p.get((k,),Z)
    dot=lambda a,b:sum((u*v for u,v in zip(a,b)),Z)
    hl=lambda ts:prod((x-t for t in ts),start=S.one)
    def fit(ts,ys):
        return sum((v*hl(ts[:i]+ts[i+1:])/prod(t-z for z in ts[:i]+ts[i+1:])
                    for i,(t,v) in enumerate(zip(ts,ys))),S.zero)
    T=lambda p:d.la*mono(p,3)+d.P*mono(p,4)+d.C*mono(p,5)
    q=d.Y[2:6]
    hh=d.H[2:6]
    p=fit([Z,*q],[Z,*hh])
    M=hl([Z,*q])
    assert p.degree()==4 and all(hh) and ev(M,I)
    k=6*ev(p,I)
    V=d.Q0+k-T(p)
    W=d.R+k-T(x*p)
    f=x*V-W
    a0,rem=divmod(J(p)-p*V,M)
    b,rr=divmod(J(x*p)-p*W,M)
    c,rc=divmod(J(M)+p*(T(M)-6*ev(M,I)),M)
    B0=b-x*a0
    assert not rem and not rr and not rc and a0.degree()==0 and V.degree()<=1
    tau=T(M)-6*ev(M,I)
    assert a0*tau==V*V-(1+mono(V,1))*f
    assert a0*(c-V)==-2*a0*V-(1+mono(V,1))*B0
    pol=a0*f+B0*V
    linear,R=divmod(pol,x*(x-1))
    assert not R and linear.degree()==1
    w=-mono(linear,0)/mono(linear,1)
    assert w not in d.Y[:6] and ev(V,w) and ev(f,w)
    e=-ev(B0,w)/ev(f,w)
    h=ev(p,w)+e*ev(M,w)
    assert h and e and e==mono(a0,0)/ev(V,w)
    Y=d.Y[:6]+[w]
    G=d.G[:6]+[Z]
    H=d.H[:6]+[h]
    f0=[[t**j for t in Y]for j in range(6)]+[G,H,[t*v for t,v in zip(Y,H)]]
    r7=A.linsolve(f0[:7],d.target(w,Z,h)[:7])
    assert not r7[-1]
    rows=d.rows[:6]+[r7]
    assert [len(row)for row in rows]==list(range(1,8))
    assert all([dot(row,j)for j in f0]==d.target(t,g,h) for row,t,g,h in zip(rows,Y,G,H))
    print("True seventh is the new separated fifth proper clock, all 63 literal reads, exact zero self.")
    # The new repeated 1 is now physical row eight. Its first 8 scalar/g
    # feature columns are actually independent, even at the repeat.
    p5=fit([Z,*q,w],[Z,*hh,h])
    C6=(x-1)*p5
    lc=mono(C6,6)
    assert lc
    C5=C6-lc*x**6
    Sg=lambda p:6*((ev(p,Z)+ev(p,I))/2-ev(J(p),I))
    g=d.G[-1]
    Y=Y+[I]
    G=G+[g]
    F0=[[t**j for t in Y]for j in range(7)]+[G]
    assert len(set(Y))==7 and G[1]==-G[-1] and G[1]
    # Work in the exact polynomial ring in a separate indeterminate h.
    lh=S.gens[0]  # purely a height indeterminate in the next few identities
    def commands(hd):
        v=[S.from_dict({(0,):t}) for t in d.target(I,g,Z)]
        w=[t-u for t,u in zip(d.target(I,g,I),d.target(I,g,Z))]
        return [t+u*hd for t,u in zip(v,w)]
    def eighth(hd):
        target=d.target(I,g,hd)
        wanted=(hd*ev(d.R-d.Q0,I)-ev(J(C5),I)-g*Sg(C5)-hd*ev(T(C5),I))/lc
        return A.linsolve(F0,target[:6]+[wanted,target[6]])
    a=eighth(Z)
    b=[u-v for u,v in zip(eighth(I),a)]
    r8=[u+v*lh for u,v in zip(a,b)]
    h8=H+[lh]
    yh8=[t*v for t,v in zip(Y,h8)]
    targ=commands(lh)
    C0=sum((t*v for t,v in zip(r8,h8)),S.zero)-targ[7]
    C1=sum((t*v for t,v in zip(r8,yh8)),S.zero)-targ[8]
    assert C1==C0 and C0.degree()==2
    assert all(sum((t*v for t,v in zip(r8,j)),S.zero)==u for j,u in
               zip(F0[:6]+[G],targ[:7]))
    # Audit the actual (Y-1)h input vector, including both physical 1 copies.
    assert [ev(C6,t)for t in Y]==[(t-I)*v for t,v in zip(Y,h8)]
    assert sum((u*ev(C6,t)for u,t in zip(r8,Y)),S.zero)==lh*ev(d.R-d.Q0,I)
    # Live degree-six h representative is independent of choosing either root.
    cc,bb,aa=[mono(C0,i)for i in range(3)]
    dis=bb*bb-4*aa*cc
    assert aa and cc and ev(C0,2*ev(p5,I))
    assert b[-1]
    hzero=-a[-1]/b[-1]
    assert not ev(C0,hzero)
    hexact=[-bb/aa-hzero,hzero]
    assert hexact[0]!=hexact[1] and all(hexact)
    true_rows=[]
    for h0 in hexact:
        assert not ev(C0,h0)
        r=eighth(h0)
        assert r==[ev(t,h0)for t in r8]
        HH=H+[h0]
        F=F0[:6]+[G,HH,[t*v for t,v in zip(Y,HH)]]
        A8=rows+[r]
        assert [len(row)for row in A8]==list(range(1,9))
        assert all([dot(row,j)for j in F]==d.target(t,g,v)for row,t,g,v in zip(A8,Y,G,HH))
        true_rows.append(A8)
    assert true_rows[0][-1][-1] and not true_rows[1][-1][-1]
    assert d.la and mono(d.C,3)
    # Outward real embedding brackets; the actual equalities above are field
    # identities and hold at each root of this exact height quadratic.
    ctx.dps=180
    c0=lambda x:arb(str(x))
    f0=arb_poly([c0(d.pol.nth(k))for k in range(5)])
    lo,hi=Q(".938"),Q(".939")
    sign=lambda x:1 if x>0 else -1 if x<0 else 0
    s=sign(f0(c0(lo)))
    assert s*sign(f0(c0(hi)))==-1
    for _ in range(280):
        t=(lo+hi)/2
        v=sign(f0(c0(t)));assert v
        if v==s:lo=t
        else:hi=t
    vv=c0(lo).union(c0(hi))
    assert 0 not in f0.derivative()(vv)
    def cv(t):
        u=c0(0)
        for v in t.to_list():u=u*vv+c0(v)
        return u
    assert c0(".601")<cv(w)<c0(".602")
    assert c0(".0202")<cv(h)<c0(".0203")
    qa,qb,qc,qdis=map(cv,[aa,bb,cc,dis])
    assert c0(".264")<qdis<c0(".266")
    hh=[(-qb+s*qdis.sqrt())/(2*qa) for s in (1,-1)]
    for t,(a,b) in zip(hh,(("-.123","-.121"),("-.009","-.008"))):
        assert c0(a)<t<c0(b)
    assert all(0 not in t for t in hh)
    assert all(0 in v-cv(h)for v,h in zip(hh,hexact))
    assert c0(".514")<cv(true_rows[0][-1][-1])<c0(".516")
    assert all(0 not in t-cv(2*ev(p5,I)) for t in hh)
    print("The physical eighth returns to 1, with two simple live signed heights; exact eighth self is positive or zero respectively.")
    print("Both real eighth heights lie in the same exact quartic field; both literal 72-read replays pass.")
    print("All 72 literal scalar and marked reads, rank-eight P6+g incoming basis, and genuine degree-six pooled height representative.")
    return SimpleNamespace(Y=Y,G=G,H=H,rows=rows,r8=r8,quadratic=C0,roots=hh,
               head=d,cv=cv,w=w,h=h,p5=p5,hexact=hexact,true_rows=true_rows)

if __name__=="__main__":
    exact()
