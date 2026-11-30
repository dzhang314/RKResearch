"""Exact original old-side identities at all three guarded Boole aliases."""
from fractions import Fraction
import json
from pathlib import Path

import sympy as S
from sympy.polys.rings import ring

HERE=Path(__file__).resolve().parent
sqrt=S.sqrt(305)
K=S.QQ.algebraic_field(sqrt)
R,X=ring("c",K)


def tree_orders(lim):
    by=[[],[()]]
    sz={():1}
    for n in range(2,lim+1):
        prev=[t for a in by for t in a]
        def forest(total,start):
            if not total:
                yield ()
            for i in range(start,len(prev)):
                tr=prev[i]
                if sz[tr]<=total:
                    for tail in forest(total-sz[tr],i):
                        yield (tr,*tail)
        new=list(forest(n-1,0))
        assert len(set(new))==len(new)
        by.append(new)
        sz.update({t:n for t in new})
    return by,sz


def old_data(rho):
    j=json.loads((HERE.parent/"dirk13-two-free-copy-eight-bank/generic-eight.json").read_text())
    rr=K.from_sympy(rho)
    def ev(x):
        def poly(y):
            r=K.zero
            for t in y[::-1]:
                r=r*rr+K.from_sympy(S.Rational(t))
            return r
        return poly(x[0])/poly(x[1])
    A=[[ev(t)for t in r]for r in j["A"]]
    D=[[ev(t)for t in r]for r in j["D"]]
    c=[ev(t)for t in j["c"]]
    return A,D,c,rr


def dot(a,b):
    return sum((x*y for x,y in zip(a,b)),K.zero)


def rank(rows):
    saved=[]
    for vv in rows:
        v=list(vv)
        for j,u in saved:
            z=v[j]
            v=[a-z*b for a,b in zip(v,u)]
        if any(v):
            j=next(j for j,t in enumerate(v)if t)
            saved.append((j,[a/v[j]for a in v]))
    return len(saved)


def coeff(q,n):
    return [q.get((j,),K.zero)for j in range(n)]


def cert(name,rho,passive=False):
    A,D,c,rr=old_data(rho)
    n=len(c); assert n==8 and all(len(r)==n for r in [*A,*D])
    unit=[K.one]*n
    assert [sum(r,K.zero)for r in A]==c
    assert all(not A[i][j]for i in range(n)for j in range(i+1,n))
    dec=lambda v: R.from_dict({(j,):dot(r,v) for j,r in enumerate(D)})
    assert len(D)==6
    assert all(dec([x**j for x in c])==X**j for j in range(6))
    h=[dot(r,[z*z for z in c])-v**3/3 for r,v in zip(A,c)]
    ch=[v*g for v,g in zip(c,h)]
    assert not dec(h) and not dec(ch)
    assert rank([[x**j for x in c]for j in range(6)]+[h,ch])==8
    B=X*(X-1)*(X-rr)
    assert c[0]==K.zero and c[5]==K.one and c[7]==rr
    copies=(0,5,7,6) if passive else (0,5,7)
    def literal(i,primitive):
        return [sum((r[j]*c[i]**(s+int(primitive))/(s+1 if primitive else 1)
                    for s,r in enumerate(D)),K.zero)for j in range(n)]
    assert all(literal(i,False)==[K.convert(int(i==j))for j in range(n)]for i in copies)
    assert all(literal(i,True)==A[i] for i in (0,5,7))
    if passive:
        assert c[6]==-K.one
        assert [a-b for a,b in zip(A[6],literal(6,True))]==[K.convert(S.Rational(71,264))*v for v in D[5]]
    C=B*(X+1) if passive else B
    dirty=[]
    for j in (2,3,4):
        p,r=divmod(dec([x**j*y for x,y in zip(c,h)]),C)
        assert not r and (not p or p.degree()<=(1 if passive else 2))
        dirty.append(coeff(p,3))
    assert rank(dirty[:2])==2
    assert rank(dirty)==(2 if passive else 3)
    if passive:
        bush= X**6-dec([x**6 for x in c])
        q,r=divmod(bush,C)
        assert not r and q.degree()==2 and q[(2,)]==K.one

    sig=(B*B).diff(X)
    tree,sz=tree_orders(7)
    assert [len(t)for t in tree[1:]]==[1,1,2,4,9,20,48]
    val={():unit}
    scalar={():Fraction(1)}
    counts,qs=[],[]
    for m in range(1,8):
        nz=0
        for t in tree[m]:
            if t:
                v=unit.copy()
                nu=Fraction(1)
                for child in t:
                    v=[w*dot(r,val[child]) for w,r in zip(v,A)]
                    nu*=scalar[child]/sz[child]
                val[t],scalar[t]=v,nu
            exact=X**(m-1)*K.convert(scalar[t])-dec(val[t])
            q,r=divmod(exact,B)
            assert not r and (not q or q.degree()<=3)
            if m<=5: assert not exact
            elif m==6:
                ss,r=divmod(exact,sig)
                assert not r and (not ss or ss.degree()==0)
            else: qs.append(coeff(q,4))
            nz+=bool(exact)
        counts.append(nz)
    assert counts[5]>0 and rank(qs)==4
    print(name+": 85 old rooted copy profiles pure; size-seven pure-residual rank four.")
    print("Nonzero old pure-residual counts",counts,"; dirty quotient rank",rank(dirty))
    if passive:
        print("Passive fourth exact evaluator; single primitive defect 71/264 times the degree-five decoder row.")


def build():
    cert("rho_minus",(165-3*sqrt)/340)
    cert("rho_plus",(165+3*sqrt)/340)
    cert("rho_negative",S.Rational(-5,3),passive=True)


if __name__=="__main__":
    build()
