#!/usr/bin/env python3
"""The original half-trapezoid ninth with five old measured copies, all rho6=0."""
from functools import lru_cache
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from math import prod
from pathlib import Path
from sympy import CRootOf, Matrix, Poly, QQ, Rational as Q, cancel, oo

root = Path(__file__).resolve().parents[1]
base = root / "dirk14-degree-seven-half-trapezoid-old"
assert sha256((base / "SHA256SUMS").read_bytes()).hexdigest() == (
    "dd16c665a825f6554c46d432f0f6b9e9b2fdedead0cb5fc0d58447b46dd37e3b"
)
spec = spec_from_file_location("ordered_donor_bank", base / "replay.py")
prior = module_from_spec(spec)
spec.loader.exec_module(prior)
t = prior.t


def dot(a,b,z):
    return sum((i*j for i,j in zip(a,b)),z)


def gauss(rows,O,Z):
    """Exact row reduction and its pivot count, with bounded physical columns."""
    a=[list(v)for v in rows]
    piv=[]
    for j in range(len(a[0]) if a else 0):
        k=next((k for k in range(len(piv),len(a))if a[k][j]),None)
        if k is None:
            continue
        u=len(piv)
        a[u],a[k]=a[k],a[u]
        q=O/a[u][j]
        a[u]=[v*q for v in a[u]]
        for k in range(len(a)):
            q=a[k][j]
            if k!=u and q:
                a[k]=[p-q*r for p,r in zip(a[k],a[u])]
        piv.append(j)
    return a,piv


def fixture():
    old=prior.nine_and_copies()
    P=old["P"]
    K=Poly(1575*t**4-3960*t**3+3418*t**2-1108*t+80,t,domain=QQ)
    C=Poly(35*t**3-60*t**2+30*t-4,t,domain=QQ)
    p=prior.univar(P.nullspace()[0][:6]).as_expr()
    J=lambda u:Poly(u,t,domain=QQ).integrate().as_expr()
    assert cancel(p-t*(t-1)*C.as_expr()/105)==0
    oldc=old["c"][:9]
    oldh=old["h"][:9]
    assert P.rank()==9 and Matrix(prior.columns(oldc,oldh,old["g"][:9])[6:]+[[x**3*h for x,h in zip(oldc,oldh)]]).rank()==5
    def scalar_part(z):
        v,q=P.gauss_jordan_solve(Matrix(z))
        v=v.subs({r:0 for r in q})
        return prior.univar(v[:6]).as_expr()
    S=scalar_part([x**6 for x in oldc])
    rho=J(S)+(t**6-S)*J(p)/p-t**7/7
    assert cancel(rho-t**3*(t-1)**3*K.as_expr()/(1890*C.as_expr()))==0
    D=scalar_part([x**3*h for x,h in zip(oldc,oldh)])
    sig=J(D)-D*J(p)/p
    H=Poly(23*t*t-38*t+16,t,domain=QQ)
    assert H.discriminant()==-28
    assert cancel(sig-2*t**3*(t-1)**3*H.as_expr()/(2835*C.as_expr()))==0
    assert K.gcd(C)==K.gcd(H)==Poly(1,t,domain=QQ)
    assert K.is_irreducible and K.count_roots(-oo,oo)==2
    lo,hi=Q(99,1000),Q(1,10)
    assert K.count_roots(lo,hi)==1 and K.count_roots(-oo,lo)==0
    assert K.eval(lo)>0>K.eval(hi)
    y=CRootOf(K.as_expr(),0)
    assert lo<y<hi
    fld=QQ.algebraic_field(y)
    cv,O,Z=fld.convert,fld.one,fld.zero
    y=cv(y)
    c=list(map(cv,oldc))
    h=list(map(cv,oldh))
    g=list(map(cv,old["g"][:9]))
    rows=[[cv(x)for x in row]for row in old["rows"][:9]]
    cp=lambda j:[x**j for x in c]
    hp=lambda j:[u*x**j for u,x in zip(h,c)]
    mark=lambda j:[u*x**j for u,x in zip(g,c)]
    features=lambda deg:[cp(j)for j in range(deg+1)]+[hp(0),hp(1),hp(2),g]
    def append(y,inds,deg):
        assert y not in c and y
        pre=len(c)
        c.append(y); h.append(Z); g.append(Z)
        F=[[v[i] for i in inds+[pre]] for v in features(deg)]
        rhs=[y**(j+1)/cv(j+1)for j in range(deg+1)]+[Z]*4
        aug,piv=gauss([list(row)+[b]for row,b in zip(F,rhs)],O,Z)
        assert piv==list(range(len(F))) and len(F)==len(inds)+1
        coeff=[q[-1]for q in aug]
        assert all(dot(v,coeff,Z)==b for v,b in zip(F,rhs))
        row=[Z]*(pre+1)
        for i,x in zip(inds+[pre],coeff):
            row[i]=x
        rows.append(row)
        assert all(dot(row,v,Z)==b for v,b in zip(features(deg),rhs))
        return row
    row=append(y,list(range(9)),5)
    assert dot(row,cp(6),Z)==y**7/cv(7)
    assert dot(row,hp(3),Z) and row[-1]
    for z in (Q(1,3),Q(9,10)):
        append(cv(z),list(range(10)),6)
    pure=(0,7,9,10,11)
    assert len(set(c))==12 and all(len(row)==i+1 for i,row in enumerate(rows))
    assert [i for i,v in enumerate(h)if not v]==list(pure)
    assert all(not g[i]for i in pure)
    for i in pure:
        assert all(dot(rows[i],cp(j),Z)==c[i]**(j+1)/cv(j+1)for j in range(7))
        assert all(not dot(rows[i],v,Z)for v in features(6)[7:])
    r=lambda a:len(gauss(a,O,Z)[1])
    assert r(features(7))==12
    C5targets = [prior.target(x,a,b)for x,a,b in
                 zip(map(fld.to_sympy,c),map(fld.to_sympy,h),map(fld.to_sympy,g))]
    assert all(dot(row,v,Z)==cv(y)for i,row in enumerate(rows)for v,y in
               zip(features(5),C5targets[i]))
    print("Unique smaller real quartic root in (99/1000,1/10); original physical columns and isolated nonzero independent grade-eight mark.")
    print("Five actual measured copies, zero true sixth print on all five, full square degree-seven decoder.")

    @lru_cache(None)
    def phi(T):
        if not T:
            return [O]*len(c)
        U=[[dot(row,phi(S),Z)for row in rows]for S in T]
        return [prod(v,start=O)for v in zip(*U)]

    dev,counts,dims=[],[],[]
    for j in range(1,9):
        for T in prior.trees(j):
            dif=[u-v/cv(prior.den(T)//j)for u,v in zip(phi(T),cp(j-1))]
            past=pure if j<=7 else (0,7)
            assert all(not dif[i] for i in past)
            dev.append(dif)
        counts.append(len(dev))
        dims.append(r(dev))
    assert counts==[1,2,4,8,17,37,85,200]
    assert dims[:7]==[0,0,0,1,2,4,5]
    marks=features(5)[6:]
    assert [r(marks+[hp(3),mark(1)]+[hp(j)for j in range(4,4+k)]+
              [mark(j)for j in range(2,2+k)])for k in range(3)]==[5,6,7]
    print("All 200 original rooted profiles; true F4,F5,F6,F7,F8 ranks:",tuple(dims[3:]))
    rho6=[dot(row,cp(6),Z)-x**7/cv(7)for row,x in zip(rows,c)]
    V=marks+[hp(3),mark(1),hp(4),mark(2)]
    assert r(V)==6 and r(V+[rho6])==7
    assert dot(rows[7],cp(7),Z)-O/cv(8)==cv(Q(-17,88200))
    print("The zero-printed original rho6 remains independent of F7 + cF7; true endpoint seventh print = -17/88200.")
    return locals()


if __name__=="__main__":
    fixture()
