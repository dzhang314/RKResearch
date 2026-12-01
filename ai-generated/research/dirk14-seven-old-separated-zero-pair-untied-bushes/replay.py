"""Literal independent h and D2 bush repair, not an order-eleven extension."""
from pathlib import Path
import sys
from fractions import Fraction
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'dirk14-seven-old-separated-zero-pair-radius-cofactor'))
from bind_tie import build,dd,moments,physical,o

def independent(T,N,D):
    C,UU,V,axis=D
    G=T.G;Z=G.Z;O=G.O
    r=C['r'];k=C['k'];m=C['compat']
    v=m([C['ycontact']]);p=m([r,O]);q=m([Z,r,O])
    assert o.rank([p,q])==2
    s,t=o.solve([[u,w]for u,w in zip(p,q)],[-u for u in v])
    R=[C['ycontact']+r*s,s+r*t,t]
    assert m(R)==[Z,Z]
    h=[Z,Z]+[k.val(R,x)/((x*x-O)*dd(k,V,x))for x in UU[2:]]
    h[-1]=T.d[-1]*T.xx[-1]
    h[2]-=h[-1]
    assert h[2]+h[-1] and h!=T.atr(N,T.d) and G.dot(h,axis)==Z
    E,_=T.extra
    q=[T.duald(p,h)for p in T.rep[0]]
    g0=T.atr(N,T.d)
    e=E+T.hlin+q+[T.dual(axis,2)]
    b=[Z]*len(E)+[a-b for a,b in zip(h,g0)]+[-G.dot(h,T.act(N,p))for p in T.rep[0]]
    b.append(-G.dot(T.defect(N,2),axis))
    f=G.affine(e,b)
    print("Independent actual h and both new degree-eight reads: undivided affine ranks",f[:2],flush=True)
    assert f[:2]==(40,40) and len(f[3])==5 and f[2] is not None
    A=T.add(N,f[2]);d2=T.defect(A,2)
    assert T.atr(A,T.d)==h and not any(G.dot(T.atr(A,h),q)for q in T.P[0])
    assert T.defect(A,1)==T.d and not G.dot(d2,axis)
    with physical(T,A) as (K,M,b,c,cl,D,E):
        z=[x**8 for x in c]
        X=[o.dot(row,z)for row in M]
        Y=[o.dot(row,X)for row in M]
        assert o.dot(b,X)==o.O/90
        assert o.dot(b,[x*x*y for x,y in zip(c,X)])==o.O/108
        assert o.dot(b,[x*y for x,y in zip(c,Y)])==o.O/1080
    print("Both previously failing literal size-twelve c⁸ families are now paid, without claiming order eleven.",flush=True)
    return T,A,e,f[3]


def literal(T,N):
    G=T.G
    h=T.atr(N,T.d);d2=T.defect(N,2)
    x,y=T.xx[-1],T.xx[-2]
    lam=2*(3*x-y)*(x-y)/(3*x*x)
    eta=x*(G.q(4,3)-lam)
    assert d2!=[lam*g+eta*d for g,d in zip(h,T.d)]
    assert any(G.dot(T.atr(N,d2),q)for q in T.P[0])
    with physical(T,N) as (K,A,b,c,cl,D,E):
        Z,O=o.Z,o.O
        ts,sz=o.trees(11)
        v={():[O]*20}
        alpha={():Fraction(1)}
        a={():c}
        fail={}
        first=None
        for k in range(1,12):
            for t in ts[k]:
                if t:
                    p=[O]*20
                    n=Fraction(1)
                    for u in t:
                        if u not in a:a[u]=[o.dot(row,v[u])for row in A]
                        p=[x*y for x,y in zip(p,a[u])]
                        n*=alpha[u]/sz[u]
                    v[t],alpha[t]=p,n
                n=K.convert(alpha[t])
                if o.dot(b,v[t])!=n/k:
                    fail[k]=fail.get(k,0)+1
                    if not first:first=(k,t)
                if k<7:
                    assert all(z==n*o.power(x,k-1)for z,x in zip(v[t][7:],cl))
                elif k==7:
                    assert all(z==n*o.power(x,k-1)for z,x,w in zip(v[t],c,b)if w)
        assert fail=={11:240} and first==(11,((),(),(((),)*6,)))
        av=[o.dot(row,[x**6 for x in c])for row in A]
        uv=[o.dot(row,av)for row in A]
        assert 616*o.dot(b,[x*x*y for x,y in zip(c,uv)])!=O
        print("True original rooted result, exact order ten; size-eleven failure census",fail,first,flush=True)
        assert sum(map(len,ts[1:11]))==1205 and len(ts[11])==1842
        cnt=0
        for t in ts[7]:
            for k in range(7):
                assert o.dot(b,[o.power(x,k)*y for x,y in zip(c,a[t])])==K.convert(alpha[t])/(7*(8+k))
                cnt+=1
        assert cnt==336
        print("All 336 original retained size-seven mixed reads still pass.",flush=True)


def run():
    r='9/16'
    T,N=build(r)
    T,N,E,K=independent(T,N,moments(T,N,r))
    literal(T,N)

if __name__=="__main__":
    run()
