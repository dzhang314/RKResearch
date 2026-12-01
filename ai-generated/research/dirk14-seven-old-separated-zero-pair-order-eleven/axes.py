"""Release the true shallow D2 read without editing the order-ten witness."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'dirk14-seven-old-separated-zero-pair-order-ten'))
from core import run as low,o,S
from sympy.polys.rings import ring

def scaled(v,w,t):
    return [a+t*b for a,b in zip(v,w)]

def first_tree(T,N):
    G=T.G
    K=S.QQ.algebraic_field(S.sqrt(15),G.radical)
    x=K.from_sympy(G.K.ext.as_expr())
    xx=[x**i for i in range(G.Kdeg)]
    def E(v):
        return sum((K.from_sympy(S.Rational(str(a)))*b for a,b in zip(v.to_list()[::-1],xx)),K.zero)
    old=o.K,o.Z,o.O,o.R,o.X
    R,X=ring("X",K)
    o.K,o.Z,o.O,o.R,o.X=K,K.zero,K.one,R,X
    Z,O=o.Z,o.O
    try:
        co,ho,Ao,D=o.named()
        cl=list(map(E,T.cl));w=list(map(E,T.w));v=list(map(E,T.bold))+w
        A0=[list(map(E,r))for r in N]
        dec=[D([O if i==j else Z for i in range(7)])for j in range(7)]
        c=co+cl
        A=Ao+[[o.J(p,x)-o.dot(r,[o.val(p,y)for y in cl])for p in dec]+r
               for x,r in zip(cl,A0)]
        assert len(c)==len(A)==20 and all(len(row)==i+1 for i,row in enumerate(A))
        assert [sum(row,Z)for row in A]==c
        assert w[:2]==[Z,Z] and w[2]==O and w[-1]==-O and cl[2]==cl[-1]
        raw=[o.dot(row,[z**7 for z in c])for row in A]
        return 88*o.dot(v,[z*z*y for z,y in zip(c,raw)])-O
    finally:o.K,o.Z,o.O,o.R,o.X=old

def scout():
    T,N0=low()
    G=T.G;Z=G.Z;O=G.O
    E,b=T.extra
    ca=G.affine(E,b)
    assert ca[:2]==(34,34)
    N=T.add(T.N0,ca[2])
    assert first_tree(T,N0) and not first_tree(T,N)
    print("Released exact D2 shallow axis pays the first original 88-read.",flush=True)
    h=T.atr(N,T.d)
    d2=T.defect(N,2)
    assert list(T.w[:2])==[Z,Z] and T.w[2]==O and T.w[-1]==-O
    hlin=T.hlin
    dlin=[T.dual(v,2)for v in T.coord]
    ims=[[G.dot(r,v)for r in hlin+dlin]for v in ca[3]]
    dims=(o.rank([z[:13]for z in ims]),o.rank([z[13:]for z in ims]),o.rank(ims))
    assert dims==(3,3,5)
    print("Raw h, D2 and joint affine image ranks",*dims,flush=True)
    return T,N,ca,ims,h,d2

if __name__=="__main__":scout()
