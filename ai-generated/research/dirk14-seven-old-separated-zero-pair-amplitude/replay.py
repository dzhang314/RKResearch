"""Bind uniform all-tree amplitude cancellation to the exact restored physical chart."""
from copy import copy
from fractions import Fraction
from pathlib import Path
import sys

from sympy.polys.rings import ring

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'dirk14-seven-old-separated-zero-pair-order-ten'))
from core import Small,Sep,S,o


def replay():
    G=Small(["5/9","3/11","1/3"])
    T=Sep(G)
    assert all(not G.dot(q,v)for q in T.bm for v in T.Sv)
    assert all(G.dot(row,v)==G.J(p,x)for x,row in zip(T.cl[2:],T.N0[2:])
               for p,v in zip(G.Sig,T.Sv))
    # Only the terminal row ever uses the changed pair weight in a charge.
    assert all(3<=j<i<=12 for i,j in T.ix)
    end=[i for i,(a,b) in enumerate(T.ix)if a==12]
    assert len(end)==9
    K=S.QQ.algebraic_field(S.sqrt(15),G.radical)
    F=K.from_sympy(G.K.ext.as_expr())
    rf=[F**j for j in range(G.Kdeg)]
    E=lambda v:sum((K.from_sympy(S.Rational(str(c)))*x for c,x in zip(v.to_list()[::-1],rf)),K.zero)
    save=o.K,o.Z,o.O,o.R,o.X
    R,X=ring("X",K)
    o.K,o.Z,o.O,o.R,o.X=K,K.zero,K.one,R,X
    Z,O=o.Z,o.O
    try:
        co,_,Ao,D=o.named()
        cl=list(map(E,T.cl));c=co+cl
        assert len(c)==20 and c[9]==c[-1]
        dec=[D([O if j==i else Z for j in range(7)])for i in range(7)]
        ee=[[o.val(p,x)for x in cl]for p in dec]
        def matrix(N):
            M=[list(map(E,row))for row in N]
            A=Ao+[[o.J(p,x)-o.dot(q,v)for p,v in zip(dec,ee)]+q for x,q in zip(cl,M)]
            assert [sum(a,Z)for a in A]==c and all(len(a)==i+1 for i,a in enumerate(A))
            return A
        A0=matrix(T.N0)
        e=9;f=19
        early=A0[e]+[Z]*(20-len(A0[e]))
        xi=O-c[e]
        assert xi and A0[-1]==[a+xi*((j==f)-(j==e))for j,a in enumerate(early)]
        ss=[R.from_dict({k:E(v)for k,v in p.items()})for p in G.Sig]
        vec=lambda p:[p.get((i,),Z)for i in range(6)]
        sv=list(map(vec,ss))
        assert o.rank(sv)==3
        trees,sz=o.trees(7)
        V={():[O]*20};J={():c};num={():Fraction(1)}
        for k in range(1,8):
            for t in trees[k]:
                if t:
                    v=[O]*20
                    q=Fraction(1)
                    for u in t:
                        if u not in J:J[u]=[o.dot(row,V[u])for row in A0]
                        v=[a*b for a,b in zip(v,J[u])]
                        q*=num[u]/sz[u]
                    V[t],num[t]=v,q
                v=V[t]
                assert v[e]==v[f]
                z=D(v[:7])
                le=K.convert(num[t])
                if k<=6:
                    assert all(a==le*o.power(x,k-1)for a,x in zip(v[7:],cl))
                    d=X**(k-1)*le-z
                    assert o.rank([*sv,vec(d)])==3
                    if k<=5:assert not d
        assert sum(map(len,trees[1:7]))==37
        used=None
        for j in end:
            p=[G.O if i==j else G.Z for i in range(len(T.ix))]
            A1=matrix(T.add(T.N0,p))
            L=[a-b for a,b in zip(A1[-1],A0[-1])]
            assert not L[-1] and A1[e]==A0[e]
            assert all(not o.dot(L,V[t])for r in trees[1:7]for t in r)
            for t in trees[7]:
                r=o.dot(L,V[t])
                if r and used is None:used=(p,A1,L,t,r)
        assert used is not None
        print("Base co-site row difference and all nine terminal charge directions checked on the 37 true low profiles.",flush=True)

        p,A,L,t,r=used
        rho=-2*G.O
        U=copy(T)
        U.w=list(T.w)
        U.w[2],U.w[-1]=rho,-rho
        A2=matrix(U.add(U.N0,p))
        assert A2[:-1]==A[:-1] and A2[-1]==[a+v/E(rho)for a,v in zip(A0[-1],L)]
        assert A[-1]==[a+v for a,v in zip(A0[-1],L)]
        b1=list(map(E,T.bold+T.w))
        b2=list(map(E,U.bold+U.w))
        assert b1[e]==O and b1[f]==-O and b2[e]==-2*O and b2[f]==2*O
        assert all(a==b for i,(a,b)in enumerate(zip(b1,b2))if i not in (e,f))
        # The first possible two-large-child tree: [u,u] for an actual seven-node u.
        aa=[o.dot(row,V[t])for row in A]
        ab=[o.dot(row,V[t])for row in A2]
        w1=o.dot(b1,[v*v for v in aa])
        w2=o.dot(b2,[v*v for v in ab])
        assert aa[f]-aa[e]==r and ab[f]-ab[e]==r/E(rho)
        assert w2-w1==r*r*(O-O/E(rho)) and w1!=w2
        print("Sharp limitation in the restored chart: a genuine size-fifteen original tree changes at amplitudes 1 and -2.",flush=True)
        print("All-tree invariance through fourteen follows from the single-large-child induction in README.md.",flush=True)
    finally:
        o.K,o.Z,o.O,o.R,o.X=save


if __name__=="__main__":
    replay()
