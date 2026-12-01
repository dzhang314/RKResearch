"""Exhaust the complete regular h line, including the rank-zero D2 pole."""
from whole_line import axis,det,ring
from itertools import combinations
from functools import reduce


def audit(L):
    T,P,_,_,piv,M,B=axis(L)
    G=T.G;Z=G.Z
    U,t=ring("z",G.K)
    assert all(M[i][j]*M[k][l]==M[i][l]*M[k][j]for i,k in combinations(range(4),2)
               for j,l in combinations(range(4),2))
    dg=lambda p:max(map(sum,p),default=-1)
    df=lambda p,j:max((m[j]for m in p),default=-1)
    dp=lambda p:max((a+b for _,a,b in p),default=-1)
    gcd=lambda aa,R:reduce(lambda a,b:a.gcd(b),aa,R.zero)
    coeff=lambda p,i,j:U.from_dict({(k,):x for (k,s,v),x in p.items()if (s,v)==(i,j)})
    embed=lambda p:P.from_dict({(k,0,0):x for (k,),x in p.items()})
    pv=coeff(piv,0,0)
    assert pv.degree()==2 and embed(pv)==piv and pv.get((0,),Z)
    shape=t*pv
    q=gcd((p for a in M for p in a),P)
    a,j=next((i,j)for i,row in enumerate(M)for j,p in enumerate(row)if p)
    cs=[M[a][j]*B[k]-M[k][j]*B[a]for k in range(4)if k!=a]
    g=gcd(cs,P)
    assert list(map(dg,cs))==[6,6,6]
    assert [dg(q),dg(g),dp(q),dp(g)]==[3,4,1,1]
    qf=q.factor_list()[1]
    gf=g.factor_list()[1]
    assert len(qf)==2 and len(gf)==3 and all(n==1 for _,n in qf+gf)
    qvar=next(aa for aa,_ in qf if dp(aa))
    gvar=next(aa for aa,_ in gf if dp(aa))
    assert qvar.monic()==gvar.monic() and dp(qvar)==1
    assert all(dg(aa)==1 and not shape.rem(coeff(aa,0,0))for aa,_ in qf+gf if not dp(aa))
    reduced=[c.exquo(g)for c in cs]
    assert all(dp(c)==1 for c in reduced)
    R=det([[coeff(c,0,0),coeff(c,1,0),coeff(c,0,1)]for c in reduced],U)
    sqfree=lambda p:p.exquo(p.gcd(p.diff(t))).monic()
    assert R.degree()==2 and sqfree(R).degree()==1 and not pv.rem(sqfree(R))
    l0,l1,l2=(coeff(qvar,i,j)for i,j in [(0,0),(1,0),(0,1)])
    assert [l.degree()for l in (l0,l1,l2)]==[1,1,1] and l1.gcd(l2)==U.one
    print("Away from the D2 pole the only reduced determinant root is an excluded h pivot.",flush=True)
    for k in [1,2]:
        Ls,Lv=(l1,l2)if k==1 else(l2,l1)
        P0,tt,v=ring("tau,v",G.K)
        lift=lambda q:P0.from_dict({(n,0):x for (n,),x in q.items()})
        ds=lift(Ls)
        S=-(lift(l0)+lift(Lv)*v)
        def sub(p):
            d=max((m[k]for m in p),default=0)
            return sum((tt**m[0]*S**m[k]*v**m[3-k]*ds**(d-m[k])*x for m,x in p.items()),P0.zero)
        assert all(not sub(p)for r in M for p in r)
        bb=[sub(p)for p in B]
        assert all(df(p,1)==1 for p in bb)
        cf=lambda p,j:U.from_dict({(n,):x for (n,i),x in p.items()if i==j})
        rr=[[cf(p,0),cf(p,1)]for p in bb]
        j=gcd((a*d-b*c for (a,b),(c,d) in combinations(rr,2)),U)
        assert j and sqfree(j).degree()==3 and not (shape*Ls).rem(sqfree(j))
    print("Both rank-zero D2 pole orientations fail their actual RHS; all square-free guards checked.",flush=True)
