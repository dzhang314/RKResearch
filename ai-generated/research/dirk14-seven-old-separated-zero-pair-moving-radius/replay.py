"""Rebuild and check the literal twenty original stages at changed radii."""
from contextlib import contextmanager
from fractions import Fraction
from radius_raw import o,S,build,ring
from moving_scalar import geometry
from d3_probe import data,pencil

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

def physical_checks(T,N):
    G=T.G
    d=T.defect(N,1);d2=T.defect(N,2)
    assert d==T.d
    h=T.atr(N,d)
    d3=T.defect(N,3)
    with physical(T,N) as (K,A,b,c,cl,D,E):
        Z,O=o.Z,o.O
        x20=[O-x for x in c]
        v=[x**8 for x in c]
        F=[o.dot(r,v)for r in A]
        F2=[o.dot(r,F)for r in A]
        p=D(v[:7])
        Z0=[s-o.val(p,x)for s,x in zip(v[7:],cl)]
        B1=o.dot(b,[x*x*s for x,s in zip(c,F)])-O/108
        B2=o.dot(b,[x*s for x,s in zip(c,F2)])-O/1080
        h9=o.dot(list(map(E,h)),Z0)
        assert h9 and K.to_sympy(h9).is_negative
        assert B1==o.dot(list(map(E,d2)),Z0) and B2==-h9-B1/2
        assert B1 and B2
        assert h9==E(G.dot(h,[G.ev(G.B*G.X**6,x)for x in T.cl]))
        print("Both untied c^8 identities hold literally; actual h and D2 reads are nonzero.",flush=True)

        # The lifted original reverse defects, not substituted surrogate reads.
        dec=[D([O if j==i else Z for j in range(7)])for i in range(7)]
        evd=[[o.val(p,x)for x in cl]for p in dec]
        for j in range(7):
            qq=T.defect(N,j)
            D0=list(map(E,qq))
            Dp=[sum((b[k]*o.power(x20[k],j)*A[k][i]for k in range(i,20)),Z)
                -b[i]*x20[i]**(j+1)/(j+1)for i in range(20)]
            assert Dp==[-o.dot(D0,ev)for ev in evd]+D0
        assert h[2]+h[-1]
        assert N[:2]==[[G.Z],[G.Z,G.Z]]
        assert sum(bool(x)for x in b)==13
        t0=[x**7 for x in c]
        v0=[o.dot(r,t0)for r in A]
        assert 96*o.dot(b,[x**3*t for x,t in zip(c,v0)])==O
        trees,sz=o.trees(12)
        vals={():[O]*20};acts={():c};num={():Fraction(1)}
        fail={}
        first=None
        for i in range(1,13):
            for t in trees[i]:
                if t:
                    vt=[O]*20
                    e=Fraction(1)
                    for u in t:
                        if u not in acts:acts[u]=[o.dot(r,vals[u])for r in A]
                        vt=[x*y for x,y in zip(vt,acts[u])]
                        e*=num[u]/sz[u]
                    vals[t],num[t]=vt,e
                n=K.convert(num[t])
                if o.dot(b,vals[t])!=n/i:
                    fail[i]=fail.get(i,0)+1
                    if not first:first=(i,t)
                if i<=7 and t:
                    if i<=6:
                        assert all(x==n*o.power(y,i-1)for x,y in zip(vals[t][7:],cl))
                    else:
                        assert all(x==n*o.power(y,i-1)for x,y,w in zip(vals[t],c,b)if w)
        print("Literal count, total through eleven, size-twelve fail/total, and first failure",
              sum(map(len,trees[1:12])),fail.get(12),len(trees[12]),first,flush=True)
        assert fail=={12:1814} and first==(12,((),(),(),(((),)*6,)))
        assert sum(map(len,trees[1:12]))==3047
        S8=0
        for t in trees[8]:
            w=o.dot(b,[x**3*y for x,y in zip(c,acts[t])])
            tpass=w==K.convert(num[t])/(8*12)
            assert tpass==all(sz[u]<=6 for u in t)
            S8+=tpass
        assert S8==67 and len(trees[8])==115
        cnt=0
        for t in trees[7]:
            for i in range(7):
                assert o.dot(b,[o.power(x,i)*y for x,y in zip(c,acts[t])])==K.convert(num[t])/(7*(8+i))
                cnt+=1
        assert cnt==336
        print("All 67 shallow cubic reads and all 336 retained max-child-seven reads pass.",flush=True)


if __name__=="__main__":
    geometry()
    for r in ('111/200','9/16'):
        D=data(*build(r))
        h9,M,ds=pencil(D)
        physical_checks(*D[:2])
