"""Keep both actual Z7 actions fixed while testing the next D3 axis."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'dirk14-seven-old-separated-zero-pair-order-eleven'))
from pencil import run
from axes import o, S
from sympy.polys.rings import ring
from contextlib import contextmanager

@contextmanager
def physical(T,N):
    G=T.G
    K=S.QQ.algebraic_field(S.sqrt(15),G.radical)
    q=K.from_sympy(G.K.ext.as_expr())
    oo=[q**i for i in range(G.Kdeg)]
    def E(v):
        return sum((K.from_sympy(S.Rational(str(a)))*b for a,b in zip(v.to_list()[::-1],oo)),K.zero)
    R,X=ring("X",K)
    old=o.K,o.Z,o.O,o.R,o.X
    o.K,o.Z,o.O,o.R,o.X=K,K.zero,K.one,R,X
    Z,O=o.Z,o.O
    try:
        co,ho,Ao,D=o.named()
        cl=list(map(E,T.cl)); w=list(map(E,T.w))
        b=list(map(E,T.bold))+w; c=co+cl
        N=[[E(a)for a in row]for row in N]
        assert len(c)==20 and w[:3]==[Z,Z,O] and w[-1]==-O and cl[2]==cl[-1]
        dec=[D([O if j==i else Z for j in range(7)])for i in range(7)]
        evd=[[o.val(p,v)for v in cl]for p in dec]
        A=Ao+[[o.J(p,x)-o.dot(row,v)for v,p in zip(evd,dec)]+row
              for x,row in zip(cl,N)]
        assert all(len(r)==i+1 for i,r in enumerate(A)) and [sum(row,Z)for row in A]==c
        assert all(o.dot(b,[o.power(x,k)for x in c])==O/(k+1)for k in range(14))
        yield K,A,b,c,cl,D,E
    finally:
        o.K,o.Z,o.O,o.R,o.X=old

def first96(T,N):
    rd3=T.defect(N,3)
    with physical(T,N) as (K,A,b,c,cl,D,E):
        v=[x**7 for x in c]
        ae=[o.dot(row,v)for row in A]
        e=96*o.dot(b,[x**3*y for x,y in zip(c,ae)])-o.O
        p=D(v[:7])
        rr=[x-o.val(p,y)for x,y in zip(v[7:],cl)]
        assert e==-96*o.dot(list(map(E,rd3)),rr)
        return e

def space():
    T,N=run()
    G=T.G
    Z=G.Z
    E,R=T.extra
    h=T.atr(N,T.d)
    d2=T.defect(N,2)
    E=E+T.hlin+[T.dual(e,2)for e in T.coord]
    E=E+[T.duald(z,e)for e in [h,d2]for z in T.rep[0]]
    rr=G.affine(E,[Z]*len(E))
    assert rr[:2]==(41,41) and len(rr[3])==4
    assert first96(T,N)
    d3=T.defect(N,3)
    ee=E+[T.dual(u,3)for u in T.rep[1]]
    bb=[Z]*len(E)+[-G.dot(d3,u)for u in T.rep[1]]
    aa=G.affine(ee,bb)
    print("Fixed actual h,D2 and both Z7 actions -> add D3 shallow-Z8 rank",
          rr[:2],aa[:2],flush=True)
    assert aa[:2]==(42,42) and aa[2] is not None
    N2=T.add(N,aa[2])
    assert T.atr(N2,T.d)==h and T.defect(N2,2)==d2 and T.defect(N2,1)==T.d
    for e in [h,d2]:
        assert not any(G.dot(T.atr(N2,e),q)for q in T.P[0])
    d3=T.defect(N2,3)
    assert all(not G.dot(d3,z)for z in T.P[1]) and not first96(T,N2)
    print("The literal 96-read is repaired with both actual Z7 actions retained.",flush=True)
    im=[[G.dot(T.dual(v,3),q)for v in T.coord]for q in aa[3]]
    assert o.rank(im)==1 and len(im)==3
    print("After shallow repair, D3 image and affine dimension",o.rank(im),len(im),flush=True)
    return T,N2,ee,aa

if __name__=="__main__":
    space()
