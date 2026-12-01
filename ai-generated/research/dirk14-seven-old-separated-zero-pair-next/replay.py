"""Prove true shallow span and replay the new literal D3-repaired candidate."""
from fractions import Fraction
from d3_action_pencil import go
from scout import physical,o

def literal(T,N):
    G=T.G
    assert all(not G.dot(v,u)for v in T.bm for u in T.Sv)
    assert T.N0[:2]==[[G.Z],[G.Z,G.Z]]
    assert all(G.dot(row,v)==G.J(p,x)for x,row in zip(T.cl[2:],T.N0[2:])
               for p,v in zip(G.Sig,T.Sv))
    with physical(T,N) as (K,A,b,c,cl,D,E):
        Z,O=o.Z,o.O
        X,R=o.X,o.R
        N=[row[7:]for row in A[7:]]
        P7,P8=[[[E(v)for v in row]for row in a]for a in T.P]
        S3=[R.from_dict({m:E(v)for m,v in f.items()})for f in G.Sig]
        vec=lambda p:[p.get((i,),Z)for i in range(9)]
        Svec=list(map(vec,S3))
        assert o.rank(Svec)==3
        trees,sz=o.trees(12)
        vals={():[O]*20};acts={():c};f={():Fraction(1)}
        residual={}
        fail={};first=None
        sp7=[];sh8=[]
        n8fail=0
        for k in range(1,13):
            for t in trees[k]:
                if t:
                    v=[O]*20;n=Fraction(1)
                    for u in t:
                        if u not in acts:
                            acts[u]=[o.dot(row,vals[u])for row in A]
                        v=[a*y for a,y in zip(v,acts[u])]
                        n*=f[u]/sz[u]
                    vals[t]=v
                    f[t]=n
                y=vals[t]
                num=K.convert(f[t])
                if o.dot(b,y)!=num/k:
                    if first is None:first=(k,t)
                    fail[k]=fail.get(k,0)+1
                if k<=8:
                    p=D(y[:7])
                    z=[a-o.val(p,x)for a,x in zip(y[7:],cl)]
                    residual[t]=z
                    if k<=6:
                        assert all(a==num*o.power(x,k-1)for a,x in zip(y[7:],cl))
                        q=X**(k-1)*num-p
                        assert o.rank([*Svec,vec(q)])==3
                        if k<=5:assert not q
                    if k<=7:
                        assert all(a==num*o.power(x,k-1)for a,x,w in zip(y,c,b)if w)
                        assert all(a==num*o.power(x,k-1)for a,x in zip(y[9:],cl[2:]))
                        sp7.append(z)
                    if all(sz[u]<=6 for u in t):
                        sh8.append(z)
                    if len(t)==1 and sz[t[0]]<=7:
                        w=[a-o.dot(row,residual[t[0]])for a,row in zip(z,N)]
                        p0=D(vals[t[0]][:7])
                        f0=R.from_dict({(j+1,):u/(j+1)for (j,),u in p0.items()})-p
                        assert not o.val(f0,Z) and not o.val(f0,O) and f0.degree()<=5
                        assert w==[o.val(f0,x)for x in cl]
        for basis0,actual,d,count in [(P7,sp7,7,85),(P8,sh8,8,152)]:
            assert len(actual)==count
            assert o.rank(actual)==o.rank(basis0)==o.rank(actual+basis0)==d
        print("True original Z7 / shallow Z8 span dimensions",o.rank(sp7),o.rank(sh8),flush=True)
        assert fail=={12:1814}
        assert first==(12,((),(),(),(((),)*6,)))
        a=[o.dot(r,[x**6 for x in c])for r in A]
        b2=[o.dot(r,a)for r in A]
        assert 672*o.dot(b,[x**3*y for x,y in zip(c,b2)])!=O
        root_children=[t for t in trees[8]]
        for t in root_children:
            q=K.convert(f[t])/(8*12)
            a=acts[t] if t in acts else [o.dot(row,vals[t])for row in A]
            v=o.dot(b,[x**3*y for x,y in zip(c,a)])
            n8fail+=v!=q
            if all(sz[u]<=6 for u in t):assert v==q
        assert len(root_children)==115 and n8fail==48
        assert sum(map(len,trees[1:12]))==3047
        paid=0
        for t in trees[7]:
            for k in range(7):
                assert o.dot(b,[a*o.power(x,k)for a,x in zip(acts[t],c)])==K.convert(f[t])/(7*(8+k))
                paid+=1
        assert paid==336
        print("All 3047 original conditions through 11 still pass.",flush=True)
        print("Canonical repaired candidate full size-12 failure count and first exact failure:",
              fail[12],first,flush=True)
        print("True c-cubed padded size-eight children:",115-n8fail,"pass,",n8fail,"fail.",flush=True)
        print("All 67 shallow size-eight children and all 336 retained size-seven reads pass.",flush=True)

def run():
    T,N=go()
    literal(T,N)

if __name__=="__main__":
    run()
