"""Exact response of the actual order-12 axes at changed scalar-clock data."""
from radius_raw import build,ring,o,S
from moving_scalar import geometry
from itertools import combinations
from functools import reduce

def data(T,N):
    G=T.G;Z=G.Z
    E,_=T.extra
    h=T.atr(N,T.d);d2=T.defect(N,2)
    q=[G.ev(G.B*G.X**6,x)for x in T.cl]
    h9=G.dot(h,q)
    E=E+T.hlin+[T.dual(x,2)for x in T.coord]
    E=E+[T.duald(z,v)for v in (h,d2)for z in T.rep[0]]
    d3=T.defect(N,3)
    EE=E+[T.dual(q,3)for q in T.rep[1]]
    b=[Z]*len(E)+[-G.dot(d3,q)for q in T.rep[1]]
    f=G.affine(EE,b)
    assert f[:2]==(42,42) and len(f[3])==3
    N2=T.add(N,f[2])
    d3=T.defect(N2,3)
    assert T.atr(N2,T.d)==h and T.defect(N2,2)==d2 and all(not G.dot(d3,q)for q in T.P[1])
    assert not any(G.dot(T.atr(N2,v),q)for v in (h,d2)for q in T.P[0])
    Ds=[T.dual(v,3)for v in T.coord]
    U=next(v for v in f[3]if any(G.dot(r,v)for r in Ds))
    b=G.affine(EE+Ds,[Z]*(len(EE)+13))
    assert b[:2]==(43,43) and len(b[3])==2
    return T,N2,h9,d3,U,b[3]


def pencil(D):
    T,N,h9,d3,u,K=D
    G=T.G;O=G.O;Z=G.Z
    P,s=ring("s",G.K)
    ud=[G.dot(T.dual(v,3),u)for v in T.coord]
    nu=[[p-q for p,q in zip(a,b)]for a,b in zip(T.add(N,u),N)]
    A=[];B=[]
    for q in T.rep[0]:
        rows=[T.duald(q,j)for j in (d3,ud)]
        A.append([P.one*G.dot(rows[0],p)+s*G.dot(rows[1],p) for p in K])
        n,m=[T.act(y,q)for y in (N,nu)]
        B.append(-P.one*G.dot(d3,n)-s*(G.dot(ud,n)+G.dot(d3,m))-s*s*G.dot(ud,m))
    comb=list(combinations(range(4),2))
    assert all(A[i][0]*A[j][1]==A[i][1]*A[j][0]for i,j in comb)
    co=[p for r in A for p in r]
    aug=[A[i][k]*B[j]-A[j][k]*B[i]for i,j in comb for k in range(2)]
    g=reduce(lambda p,q:p.gcd(q),co,P.zero)
    gg=reduce(lambda p,q:p.gcd(q),aug,P.zero)
    assert g.degree()==1 and not gg.rem(g)
    z=-g.get((0,),Z)/g[(1,)]
    sub=lambda p:sum((a*(z**i if i else O)for (i,),a in p.items()),Z)
    assert not any(sub(p)for p in co)
    rest=[p.exquo(g)for p in aug]
    assert all(not r or r.degree()<=1 for r in rest)
    rows=[[p.get((0,),Z),p.get((1,),Z)]for p in rest]
    dets=[a*d-b*c for (a,b),(c,d) in combinations(rows,2)]
    sign=lambda p:int(S.sign(G.K.to_sympy(p)))
    assert sign(h9)==-1 and gg.degree()==1 and o.rank(rows)==2 and any(sub(p)for p in B)
    print("Actual h on P6 shallow test sign",sign(h9),flush=True)
    print("D3 affine remainder rank / affine pole RHS live",o.rank(rows),any(sub(p)for p in B),flush=True)
    idx=next((i for i,x in enumerate(dets)if x),None)
    print("First nonzero literal reduced D3 determinant index/sign",idx,sign(dets[idx])if idx is not None else 0,flush=True)
    print("D3 remainder symbolic gcd degree",gg.degree()-1,flush=True)
    return h9,rows,dets


if __name__=="__main__":
    geometry()
    for r in ("111/200","5/9","9/16"):
        pencil(data(*build(r)))
