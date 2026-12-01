"""Exact two-projective-chart D2 rigidity while its true upstream h stays fixed."""
from functools import reduce
from itertools import combinations
from pathlib import Path
import sys

from sympy.polys.rings import ring

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'dirk14-seven-old-separated-zero-pair-order-eleven'))
from pencil import run
from axes import o


def data():
    T,N=run()
    G=T.G;Z=G.Z
    h=T.atr(N,T.d)
    d2=T.defect(N,2)
    assert not any(G.dot(T.atr(N,q),z)for q in (h,d2)for z in T.P[0])
    E,_=T.extra
    F=E+T.hlin+[T.duald(q,h)for q in T.rep[0]]
    r=G.affine(F,[Z]*len(F))
    assert r[:2]==(39,39) and len(r[3])==6
    ds=[T.dual(v,2)for v in T.coord]
    im=[];du=[]
    for q in r[3]:
        a=[G.dot(v,q)for v in ds]
        if o.rank(im+[a])>len(im):
            im.append(a);du.append(q)
    Ffix=F+ds
    b=G.affine(Ffix,[Z]*len(Ffix))
    assert len(im)==2 and b[:2]==(41,41) and len(b[3])==4
    print("Fixed true h plus its action: six free charges and true D2 image dimension two.",flush=True)
    return T,N,b[3],im,du


def projective(state,polar):
    T,N,K,im,du=state
    G=T.G;Z,O=G.Z,G.O
    P,s=ring("s",G.K)
    u=(P.zero,P.one)if polar else(P.one,s)
    M=[];B=[]
    for q in T.rep[0]:
        n=T.act(N,q)
        d=[T.duald(q,v)for v in im]
        co=lambda k:sum((v*G.dot(p,k)for v,p in zip(u,d)),P.zero)
        M.append([co(k)for k in K]+[sum((v*co(k)for v,k in zip(u,du)),P.zero)])
        B.append(-sum((v*G.dot(p,n)for v,p in zip(u,im)),P.zero))
    ev=lambda q,a:sum((v*(a**i if i else O)for (i,),v in q.items()),Z)

    if polar:
        assert all(not p or p.degree()==0 for row in M for p in row) and all(not p or p.degree()==0 for p in B)
        m=[[ev(a,Z)for a in r]for r in M]
        b=[ev(v,Z)for v in B]
        assert o.rank(m)==1 and o.rank([r+[v]for r,v in zip(m,b)])==2
        print("Omitted projective direction: original undivided coefficient/augmented rank 1/2.",flush=True)
        return

    assert all(M[i][j]*M[k][l]==M[i][l]*M[k][j]
               for i,k in combinations(range(4),2)for j,l in combinations(range(5),2))
    a,b=next((i,j)for i,r in enumerate(M)for j,p in enumerate(r)if p and p.degree()==1)
    m=M[a][b]
    gg=[m*B[k]-M[k][b]*B[a]for k in range(4)if k!=a]
    assert all(g and g.degree()==2 for g in gg)
    q=reduce(lambda x,y:x.gcd(y),gg,P.zero)
    assert q.degree()==1 and m.gcd(q)==q
    root=-q.get((0,),Z)/q[(1,)]
    assert not any(ev(p,root)for r in M for p in r)
    assert any(ev(v,root)for v in B)
    print("Finite projective slopes: the sole augmented candidate annihilates the entire coefficient matrix, not its right side.",flush=True)


if __name__=="__main__":
    state=data()
    projective(state,False)
    projective(state,True)
