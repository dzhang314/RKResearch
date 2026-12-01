"""Full original rooted replay, with opposite early/late weights not pooled in A."""
from fractions import Fraction
from sympy.polys.rings import ring
from core import run as core,o,S


def literal(T,N):
    G=T.G
    K=S.QQ.algebraic_field(S.sqrt(15),G.radical)
    theta=K.from_sympy(G.K.ext.as_expr())
    rf=[theta**j for j in range(G.Kdeg)]
    old=(o.K,o.Z,o.O,o.R,o.X)
    R,X=ring("X",K)
    o.K,o.Z,o.O,o.R,o.X=K,K.zero,K.one,R,X
    Z,O=o.Z,o.O
    def E(v):
        return sum((K.from_sympy(S.Rational(str(c)))*x for c,x in zip(list(v.to_list())[::-1],rf)),Z)
    try:
        co,ho,Ao,D=o.named()
        cl=list(map(E,T.cl));w=list(map(E,T.w))
        b=list(map(E,T.bold))+w
        c=co+cl
        N=[list(map(E,r))for r in N]
        assert w[:2]==[Z,Z] and w[2]==O and w[-1]==-O and cl[2]==cl[-1]
        assert len(set(cl[2:]))==10 and sum(bool(x)for x in b)==13
        assert all(x not in co for x in cl[2:] if x!=O/2)
        dec=[D([O if j==i else Z for j in range(7)])for i in range(7)]
        evd=[[o.val(p,v)for v in cl]for p in dec]
        A=Ao+[[o.J(p,x)-o.dot(r,v)for p,v in zip(dec,evd)]+r for x,r in zip(cl,N)]
        assert len(A)==20 and [sum(r,Z)for r in A]==c
        assert all(len(r)==i+1 for i,r in enumerate(A))
        assert all(o.dot(b,[o.power(x,j)for x in c])==O/(j+1)for j in range(14))
        xx=[O-x for x in cl];x20=[O-x for x in c]
        def adj(z):return [sum((z[j]*N[j][i]for j in range(i,len(N))),Z)for i in range(len(N))]
        ds=[[u-v*x**(j+1)/(j+1)for u,v,x in zip(adj([q*o.power(y,j)for q,y in zip(w,xx)]),w,xx)]
            for j in range(7)]
        assert ds[0]==[Z]*13 and ds[1]==list(map(E,T.d))
        h=adj(ds[1])
        assert h[2]+h[-1]
        print("The actual paired h has nonzero pooled value.",flush=True)
        for j,d in enumerate(ds):
            truth=[sum((b[k]*o.power(x20[k],j)*A[k][i]for k in range(i,20)),Z)
                   -b[i]*x20[i]**(j+1)/(j+1)for i in range(20)]
            assert truth==[-o.dot(d,u)for u in evd]+d
        trees,sz=o.trees(11)
        vals={():[O]*20}
        f={():Fraction(1)}
        counts=[]
        failures={}
        first_failure=None
        for i in range(1,12):
            for t in trees[i]:
                if t:
                    vv=[O]*20; q=Fraction(1)
                    for j in t:
                        vv=[v*o.dot(r,vals[j])for v,r in zip(vv,A)]
                        q*=f[j]/sz[j]
                    vals[t]=vv;f[t]=q
                q=K.convert(f[t])
                if o.dot(b,vals[t])!=q/i:
                    failures[i]=failures.get(i,0)+1
                    if first_failure is None:first_failure=(i,t)
                if i<=7:
                    g=D(vals[t][:7])
                    z=[v-o.val(g,x)for v,x in zip(vals[t][7:],cl)]
                    assert all(not o.dot(d,z)for d in ds) and not o.dot(h,z)
            print("Physical original conditions size",i,len(trees[i]),"failures",failures.get(i,0),flush=True)
        assert failures=={11:575}
        assert first_failure==(11,((),(),((),)*7))
        bush=[o.dot(row,[x**7 for x in c])for row in A]
        assert 88*o.dot(b,[x*x*v for x,v in zip(c,bush)])!=O
        print("First failed original rooted shape:",first_failure,flush=True)
        S7=[(t,[o.dot(row,vals[t])for row in A])for t in trees[7]]
        for t,g in S7:
            for k in range(7):
                assert o.dot(b,[v*o.power(c0,k)for v,c0 in zip(g,c)])==K.convert(f[t])/(7*(8+k))
        print("All 336 true size-seven mixed reads through order fourteen.",flush=True)
        return A,b,c,failures
    finally:o.K,o.Z,o.O,o.R,o.X=old

def run():
    T,N=core()
    assert N
    return literal(T,N)

if __name__=="__main__":run()
