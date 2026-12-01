"""Rebuild the physical twenty rows in a common exact real number field."""
from fractions import Fraction

from sympy.polys.rings import ring

from pencil import run as solve
from axes import o, S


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
        return sum((K.from_sympy(S.Rational(str(c)))*x
                    for c,x in zip(v.to_list()[::-1],rf)),Z)

    try:
        co,ho,Ao,D=o.named()
        assert K.mod.degree()==4
        cl=list(map(E,T.cl));w=list(map(E,T.w))
        c=co+cl
        b=list(map(E,T.bold))+w
        N=[list(map(E,r))for r in N]
        assert N[:2]==[[Z],[Z,Z]] and w[:3]==[Z,Z,O] and w[-1]==-O
        assert cl[2]==cl[-1] and len(set(cl[2:]))==10
        assert len(c)==20 and sum(bool(x)for x in b)==13
        assert all(x not in co for x in cl[2:] if x!=O/2)
        assert cl[2]==o.q(1,2)-o.q(5902,140910)
        dec=[D([O if j==i else Z for j in range(7)])for i in range(7)]
        evd=[[o.val(p,v)for v in cl]for p in dec]
        A=Ao+[[o.J(p,x)-o.dot(r,v)for p,v in zip(dec,evd)]+r for x,r in zip(cl,N)]
        assert len(A)==20 and [sum(r,Z)for r in A]==c
        assert all(len(r)==i+1 for i,r in enumerate(A))
        assert all(o.dot(b,[o.power(x,j)for x in c])==O/(j+1)for j in range(14))
        xx=[O-x for x in cl];x20=[O-x for x in c]

        def adj(z):
            return [sum((z[j]*N[j][i]for j in range(i,len(N))),Z)for i in range(len(N))]

        ds=[[u-v*x**(j+1)/(j+1)for u,v,x in
             zip(adj([q*o.power(y,j)for q,y in zip(w,xx)]),w,xx)]for j in range(7)]
        assert ds[0]==[Z]*13 and ds[1]==list(map(E,T.d))
        d=ds[1]
        h=adj(d)
        x,y=xx[-1],xx[-2]
        lam=2*(3*x-y)*(x-y)/(3*x*x)
        eta=x*(o.q(4,3)-lam)
        assert ds[2]==[lam*v+eta*u for u,v in zip(d,h)]
        g=adj(h)
        assert adj(ds[2])==[lam*v+eta*u for u,v in zip(h,g)]
        assert h[2]+h[-1]
        for j,dj in enumerate(ds):
            truth=[sum((b[k]*o.power(x20[k],j)*A[k][i]for k in range(i,20)),Z)
                   -b[i]*x20[i]**(j+1)/(j+1)for i in range(20)]
            assert truth==[-o.dot(dj,u)for u in evd]+dj
        print("Twenty physical DIRK rows, exact opposite live pair and nonzero pooled h, signed P13.",flush=True)
        trees,sz=o.trees(12)
        vals={():[O]*20}
        acts={():c}
        f={():Fraction(1)}
        failures={}
        first_failure=None
        for i in range(1,13):
            for t in trees[i]:
                if t:
                    vv=[O]*20
                    q=Fraction(1)
                    for u in t:
                        if u not in acts:
                            acts[u]=[o.dot(r,vals[u])for r in A]
                        vv=[v*a for v,a in zip(vv,acts[u])]
                        q*=f[u]/sz[u]
                    vals[t]=vv
                    f[t]=q
                q=K.convert(f[t])
                if o.dot(b,vals[t])!=q/i:
                    failures[i]=failures.get(i,0)+1
                    if first_failure is None:first_failure=(i,t)
                if i<=9:
                    v=vals[t]
                    p=D(v[:7])
                    z=[a-o.val(p,x)for a,x in zip(v[7:],cl)]
                    assert not o.dot(d,z)
                    if i<=8:
                        assert not o.dot(ds[2],z) and not o.dot(h,z)
                    if i<=7:
                        assert all(not o.dot(dj,z)for dj in ds)
                        assert not o.dot(g,z) and not o.dot(adj(ds[2]),z)
                        if i<7:
                            assert all(a==q*o.power(x,i-1)for a,x in zip(v[7:],cl))
                        else:
                            assert all(a==q*o.power(x,i-1)for a,x,m in zip(v,c,b)if m)
            print("Physical original conditions size",i,len(trees[i]),
                  "failures",failures.get(i,0),flush=True)
        assert failures=={12:2350}
        assert sum(map(len,trees[1:12]))==3047 and len(trees[12])==4766
        assert first_failure==(12,((),(),(),((),)*7))
        check=[o.dot(row,[x**7 for x in c])for row in A]
        witness=96*o.dot(b,[x**3*v for x,v in zip(c,check)])-O
        assert witness
        print("First failed original rooted shape:",first_failure,flush=True)
        paid=0
        for t in trees[7]:
            vv=[o.dot(row,vals[t])for row in A]
            for k in range(7):
                assert o.dot(b,[v*o.power(c0,k)for v,c0 in zip(vv,c)])==K.convert(f[t])/(7*(8+k))
                paid+=1
        assert paid==336
        print("All 336 true size-seven mixed reads through order fourteen.",flush=True)
        return A,b,c,failures
    finally:
        o.K,o.Z,o.O,o.R,o.X=old


def run():
    out=solve()
    assert out is not None
    return literal(*out)


if __name__=="__main__":
    run()
