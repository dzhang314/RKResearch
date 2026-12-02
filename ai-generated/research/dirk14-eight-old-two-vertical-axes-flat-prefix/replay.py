"""Exact original raw reads in the three chronological flat two-pair histories."""
from sympy import Rational as Q

Z=Q(0)
tab={
    0:{0:Z},
    1:{0:Q(1,2),1:Q(1,2)},
    2:{0:Q(1,4),1:Q(3,2),2:Q(1,4)},
    3:{0:Q(3,8),1:Q(9,8),2:Q(9,8),3:Q(3,8)}
}
h0={0:Z,1:Q(1,6),2:Q(-1,6),3:Z}

def dot(u,v):
    return sum(x*y for x,y in zip(u,v))

for x in ([0,1,1,2,2,3],[0,1,2,1,2,3],[0,1,2,2,1,3]):
    w=[Q(-1) if k in (1,2) and k in x[:i] else Q(1) for i,k in enumerate(x)]
    h=[h0[k] for k in x]
    H=[a*b for a,b in zip(w,h)]
    A=[]
    for i,y in enumerate(x):
        a=x[:i+1]
        A.append([tab[y].get(k,Z)/a.count(k) for k in a])
    assert all(len(r)==i+1 for i,r in enumerate(A))
    for y in [1,2]:
        ids=[i for i,v in enumerate(x) if v==y]
        a,b=ids
        assert w[a]==-w[b] and H[a]==-H[b] and H[a]!=0
        assert A[b][b]!=0 and A[b][a]!=0
    M=[[w[i]*z/w[j] for j,z in enumerate(row)] for i,row in enumerate(A)]
    mv=lambda v:[dot(row,v) for row in M]
    wp=lambda k:[a*b**k for a,b in zip(w,x)]
    D=lambda j:[a-b/(j+1) for a,b in zip(mv(wp(j)),wp(j+1))]
    assert D(0)==D(1)==[Z]*6
    assert D(2)==H
    G=mv([t*h for t,h in zip(x,H)])
    assert G[-1]/w[-1]==Q(-3,16) and D(4)[-1]/w[-1]==Q(9,10)
    lam=D(4)[-1]/G[-1]
    assert lam==Q(-24,5)
    def hp1(v):
        for y in (1,2):
            a,b=[i for i,t in enumerate(x) if t==y]
            assert H[a]!=0 and H[b]!=0 and v[a]*H[b]==v[b]*H[a]
        assert v[0]==v[-1]==0
    hp1(D(3))
    hp1(mv(H))
    hp1([v-lam*g for v,g in zip(D(4),G)])
    for v in (D(5),mv(G)):
        eta=v[-1]/G[-1]
        hp1([a-eta*g for a,g in zip(v,G)])
    print("Actual signed six-row flat history:",x,"with two live vertical axes.")
