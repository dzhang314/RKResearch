#!/usr/bin/env python3
"""Exact old high contacts for the actual masked-origin order-13 branch."""
from functools import lru_cache
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from math import prod
from pathlib import Path
from sympy import CRootOf, Poly, QQ, Rational as Q, expand, jacobi, oo, resultant, subresultants, symbols

root=Path(__file__).resolve().parents[1]
src=root/"dirk14-degree-seven-half-trapezoid-zero-sixth-print"
assert sha256((src/"SHA256SUMS").read_bytes()).hexdigest()=="d924821b8c05e6c3d8d811df5370862ede8efedb118c6de0487909038f70eb72"
sp=spec_from_file_location("zero_print",src/"replay.py")
old=module_from_spec(sp); sp.loader.exec_module(old)
t=old.t
v=symbols("v")


def mul_box(a,b):
    vals=[x*y for x in a for y in b]
    return min(vals),max(vals)


def base_contact():
    s=old.fixture()
    K,O,Z,c=(s[k]for k in ("fld","O","Z","cv"))
    oc,oh,Ao=(s[k]for k in ("c","h","rows"))
    a=oc[9]
    F=s["features"](5)
    cols=[list(r)for r in zip(*F)][:10]

    def scalar_part(q):
        RR,piv=old.gauss([v+[b]for v,b in zip(cols,q[:10])],O,Z)
        assert piv==list(range(10))
        return Poly.from_list([K.to_sympy(r[-1])for r in RR[:6]][::-1],t,domain=K)

    d=[u*x**3 for u,x in zip(oh,oc)]
    Q6=Poly(t**6,t,domain=K)-scalar_part([x**6 for x in oc])
    D=scalar_part(d)
    JQ,JD=Q6.integrate(),D.integrate()
    assert all(not p.rep.eval(x)for p in (Q6,JQ,D) for x in (Z,O,a))
    assert all(not JD.rep.eval(x) for x in (Z,O))
    assert JD.rep.eval(a)==old.dot(Ao[9],d,Z) and JD.rep.eval(a)
    S0=Poly(expand(t*(t-1)*jacobi(5,1,2,1-2*t)),t,domain=K)
    assert all(not (S0*Poly((1-t)**j,t,domain=K)).integrate().rep.eval(O)for j in range(1,6))
    assert S0.rep.eval(a) and S0.integrate().rep.eval(O)
    amplitude=old.dot(Ao[9],d,Z)/S0.rep.eval(a)
    assert amplitude
    S=S0.mul_ground(amplitude)
    raw=Q6*(JD-S)-D*JQ
    R=raw
    while R.gcd(Q6).degree()>0:
        R=R.exquo(R.gcd(Q6))
    assert R.degree()==7
    fz=Poly(1575*t**4-3960*t**3+3418*t**2-1108*t+80,t,domain=QQ)
    u0,u1=Q(99,1000),Q(1,10)
    for _ in range(168):
        mid=(u0+u1)/2
        score=fz.eval(mid)
        assert score
        u0,u1=(mid,u1) if score>0 else (u0,mid)
    oldbox=(u0,u1)

    def coeff_box(x):
        u,w=Q(0),Q(0)
        for b in x.to_list():
            u,w=mul_box((u,w),oldbox)
            u,w=u+Q(b),w+Q(b)
        return u,w

    def at_box(p,box):
        u,w=Q(0),Q(0)
        for aa in p.rep.to_list():
            u,w=mul_box((u,w),box)
            a0,a1=coeff_box(aa)
            u,w=u+a0,w+a1
        return u,w

    l,r=Q(87,100),Q(22,25)
    assert at_box(R,(l,l))[0]>0>at_box(R,(r,r))[1]
    for _ in range(48):
        mid=(l+r)/2
        f0,f1=at_box(R,(mid,mid))
        assert f0>0 or f1<0
        l,r=(mid,r) if f0>0 else (l,mid)
    a0,a1=at_box(Q6,(l,r))
    assert a0>0 or a1<0
    assert all(not (l<=x<=r)for x in [Q(0),Q(2,3),Q(2,5),Q(4,5),Q(2,7),
                                    Q(4,7),Q(6,7),Q(1),Q(14,15)])
    assert r<u0 or u1<l
    print("Actual stripped row-eleven contact has opposite exact signs; live Q6 and all physical separations over the bracket.",flush=True)
    return locals()


def fixture():
    u=base_contact()
    R,fz,S=(u[k]for k in ("R","fz","S"))
    c10,H10,G10,A10=(u["s"][k][:10] for k in ("c","h","g","rows"))
    def back(q):
        return sum(Q(a)*v**j for j,a in enumerate(q.to_list()[::-1]))
    expr=sum(back(q)*t**j for j,q in enumerate(R.rep.to_list()[::-1]))
    eq=fz.as_expr().subs(t,v)
    norm=Poly(resultant(eq,expr,v),t,domain=QQ).clear_denoms()[1].primitive()[1]
    assert norm.degree()==28 and norm.is_irreducible
    lo,hi=u["l"],u["r"]
    assert norm.count_roots(lo,hi)==1
    idx=norm.count_roots(-oo,lo)
    x=CRootOf(norm.as_expr(),idx)
    assert lo<x<hi
    sb=Poly(subresultants(eq,expr,v)[-2],v)
    assert sb.degree()==1 and norm.gcd(Poly(sb.nth(1),t,domain=QQ)).degree()==0
    K=QQ.algebraic_field(x)
    cv,O,Z=K.convert,K.one,K.zero
    x=cv(x)
    q=lambda p,z:Poly(p,t,domain=K).rep.eval(z)
    y=-q(sb.nth(0),x)/q(sb.nth(1),x)
    assert not q(fz.as_expr(),y)

    def lift(q0):
        ans=Z
        for a in q0.to_list():
            ans=ans*y+cv(a)
        return ans

    def ev(p,x):
        ans=Z
        for q0 in p.rep.to_list():
            ans=ans*x+lift(q0)
        return ans

    # The real projection is the one from the original real y: IVT above
    # produces a root in this unique norm bracket, and the linear
    # subresultant forces its quartic coordinate.
    assert not ev(R,x) and not ev(u["raw"],x) and ev(u["Q6"],x)
    c,h,g=([lift(q0)for q0 in L]for L in (c10,H10,G10))
    A=[[lift(q0)for q0 in row]for row in A10]
    cp=lambda j:[x**j for x in c]
    hp=lambda j:[x**j*h0 for x,h0 in zip(c,h)]
    gp=lambda j:[x**j*g0 for x,g0 in zip(c,g)]
    feat=lambda degree:[cp(j)for j in range(degree+1)]+[hp(0),hp(1),hp(2),g]
    dot=lambda w,r:old.dot(w,r,Z)
    Kaction=lambda v:[dot(row,v)for row in A]
    rk=lambda F:len(old.gauss(F,O,Z)[1])

    def append(z,high):
        assert z not in c
        n=len(c)
        c.append(z); h.append(Z); g.append(Z)
        T=feat(6)+([hp(3)] if high else [])
        U=[z**(j+1)/cv(j+1)for j in range(7)]+[Z]*4
        if high:
            U.append(ev(S,z))
        aug,p=old.gauss([a+[b]for a,b in zip(T,U)],O,Z)
        assert p==list(range(n+1))
        row=[v[-1]for v in aug]
        assert [dot(row,f)for f in T]==U
        A.append(row)
        assert dot(row,hp(3))==ev(S,z)

    append(x,False)
    append(cv(Q(1,3)),True)
    pure=(0,7,9,10,11)
    assert len(set(c))==len(A)==12 and [len(row)for row in A]==list(range(1,13))
    assert Kaction(cp(0))==c and Kaction(cp(1))==[z*z/cv(2)for z in c]
    assert [a-z**3/cv(3)for a,z in zip(Kaction(cp(2)),c)]==h
    assert [cv(6)*a-cv(2)*x*x*b for a,x,b in zip(Kaction(hp(1)),c,h)]==g
    assert rk(feat(7))==12 and rk(feat(6)+[hp(3)])==12
    for i in pure:
        assert dot(A[i],hp(3))==ev(S,c[i])
        assert all(dot(A[i],cp(j))==c[i]**(j+1)/cv(j+1) for j in range(7))
        assert all(not dot(A[i],r)for r in feat(6)[7:])
    print("Irreducible norm degree 28, one guarded real embedding, literal rows 11 and 12 and all five marked Jacobi values.",flush=True)
    print("Actual old sixth prints zero; live degree-seven decoder and nonzero [c^7]D(d) by the full P6 + F7 pivot.",flush=True)

    @lru_cache(None)
    def phi(T):
        if not T:return [O]*12
        return [prod(v,start=O)for v in zip(*(Kaction(phi(child))for child in T))]

    dev=[]
    ranks=[]
    for m in range(1,9):
        for T in old.prior.trees(m):
            z=[a-x/cv(old.prior.den(T)//m)for a,x in zip(phi(T),cp(m-1))]
            assert all(not z[i]for i in (pure if m<=7 else (0,7)))
            dev.append(z)
        ranks.append(rk(dev))
    assert len(dev)==200 and ranks[:7]==[0,0,0,1,2,4,5]
    assert [rk(feat(5)[6:]+[hp(j)for j in range(3,4+k)]+[gp(j)for j in range(1,2+k)])
            for k in range(3)]==[5,6,7]
    print("All 200 original old rooted profiles; F4,F5,F6,F7,F8 ranks:",tuple(ranks[3:]),flush=True)
    return locals()


if __name__=="__main__":
    fixture()
