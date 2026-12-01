"""The third actual h direction, rather than another fixed-adjoint correction."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'dirk14-seven-old-separated-zero-pair-order-eleven'))
from pencil import run
from axes import o
from sympy.polys.rings import ring
from itertools import combinations,permutations
from functools import reduce
from operator import mul

def state():
    T,N=run()
    G=T.G;Z=G.Z
    E,R=T.extra
    a=G.affine(E,[Z]*len(E))
    assert a[:2]==(34,34) and len(a[3])==11
    h=T.atr(N,T.d)
    hi=[];di=[]
    for v in a[3]:
        hu=[G.dot(s,v)for s in T.hlin]
        if o.rank(hi+[hu])>len(hi):
            hi.append(hu);di.append(v)
    assert len(hi)==3
    a=G.affine(E+T.hlin,[Z]*(len(E)+13))
    assert a[:2]==(37,37) and len(a[3])==8
    return T,N,h,hi,di,a[3]

def matrices(data):
    T,N,h,hi,di,K=data
    G=T.G;Z=G.Z;O=G.O
    P,u,v,w=ring("u,v,w",G.K)
    H=(h,*hi)
    Nt=(N,*[[[y-x for x,y in zip(row,r)]for row,r in zip(N,T.add(N,p))]for p in di])
    mon=(P.one,u,v,w)
    C=[];b=[]
    for z in T.rep[0]:
        l=[T.duald(z,hh)for hh in H]
        C.append([sum((p*G.dot(row,k)for p,row in zip(mon,l)),P.zero)for k in K])
        nv=[T.act(n,z)for n in Nt]
        b.append(-sum((mon[i]*mon[j]*G.dot(hh,vv)for i,hh in enumerate(H)
                       for j,vv in enumerate(nv)),P.zero))
    def ev(q,vs):
        def prod(m):
            return reduce(mul,(z**i if i else O for i,z in zip(m,vs)),O)
        return sum((a*prod(i)for i,a in q.items()),Z)
    return P,C,b,ev

def det(M,P):
    n=len(M)
    return sum(((-1)**sum(p[i]>p[j]for i in range(n)for j in range(i+1,n))*
                reduce(mul,[row[i]for i,row in zip(p,M)],P.one)
                for p in permutations(range(n))),P.zero)

def project(data,mat):
    T,N,h,hi,di,K=data
    G=T.G;Z=G.Z;O=G.O
    P,C,b,ev=mat
    rank=0
    def independent(rs):
        piv=[];pr=[]
        for i,v in enumerate(rs):
            if o.rank(pr+[v])>len(pr):
                piv.append(i);pr.append(v)
        return piv,pr
    for p in [(Z,Z,Z),(O,Z,Z),(Z,O,Z),(Z,Z,O),(O,O,O),(-O,O,-O)]:
        c=[[ev(a,p)for a in row]for row in C]
        rs,rr=independent(c)
        if len(rs)>rank:
            cs,_=independent(zip(*rr));rank=len(rs)
            aa,bb,bp=rs,cs,p
    print("Moving h actual action matrix coefficient rank",rank,"pivot at",list(map(bool,bp)),flush=True)
    assert rank==2 and not any(bp)
    d=lambda W,I,J:det([[W[i][j]for j in J]for i in I],P)
    ar=[i for i in range(len(C))if i not in aa]
    bc=[j for j in range(len(C[0]))if j not in bb]
    piv=d(C,aa,bb)
    assert piv
    assert all(not d(C,aa+[i],bb+[j])for i in ar for j in bc)
    W=[row+[x]for row,x in zip(C,b)]
    ap=[d(W,aa+[i],bb+[len(K)])for i in ar]
    deg=lambda f:max(map(sum,f),default=-1)
    g=reduce(lambda x,y:x.gcd(y),ap,P.zero)
    print("Moving h pivot, augmented degrees, common / overlap",deg(piv),list(map(deg,ap)),
          deg(g),deg(g.gcd(piv)),flush=True)
    assert [deg(piv),*map(deg,ap),deg(g)]==[2,3,3,2]
    assert g.monic()==piv.monic()
    pp=[p.exquo(g)for p in ap]
    assert list(map(deg,pp))==[1,1]
    print("Reduced moving h residual degrees",list(map(deg,pp)),flush=True)
    return piv,pp,ap

def go():
    data=state()
    mat=matrices(data)
    out=project(data,mat)
    return data,mat,out
