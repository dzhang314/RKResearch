"""Exact order-ten rows and every original sufficient word identity."""
from alg import *
from itertools import product
import gzip,json,sys
def d(a,b):
    return sum((u*v for u,v in zip(a,b,strict=True)),R0)
def right(a,B):return [d(a,c)for c in zip(*B,strict=True)]
def target(f,w):
    for o in reversed(w):f=integ(f)if o=="B"else [Z]+f
    return R(sum((a/(i+1)for i,a in enumerate(f)),Z))
def freeze():
    s,X,la,q,ls=mesh(rr,R(sig))
    assert s==R0
    C=lambda a:[u*x for u,x in zip(a,X,strict=True)]
    W=[a*(1-x)for a,x in zip(la,X,strict=True)]
    def ev(f):
        f=[R(a)for a in f]
        return [sum((v*x**i for i,v in enumerate(f)),R0)for x in X]
    f4=[[Z]*i+K3 for i in range(5)]
    f3=f4[:4]
    F2=[ev(f)for f in f4]+[q,C(q),C(C(q))]
    b2=[target(f,"BB")for f in f4]+[R0]*3
    F3=[ev(f)for f in f3]+[q,C(q)]
    bV=[target(f,"CCB")for f in f3]+[R0]*2
    b3=[target(f,"BBB")for f in f3]+[R0]*2
    gp=[]
    def ig(x):
        assert x
        gp.append(x)
    def lin(A,b):return gauss(A,b,R0,ig)
    W2=lin([r[:8]for r in F2],b2)+[R0,R0]
    Vi=(0,2,3,4,5,6)
    V2=[R0]*10
    V2[7:]=[W[7]-(1+X[8])*W2[7],W[8],R0]
    vR=[z-d(r[7:],V2[7:])for z,r in zip(bV,F3,strict=True)]
    for j,w in zip(Vi,lin([[r[i]for i in Vi]for r in F3],vR),strict=True):
        V2[j]=w
    vC=(V2[6]-W[6]+(1+X[8])*W2[6])/((X[8]-X[7])*W[7])
    W3=lin([r[:6]for r in F3],[a-r[6]*W2[7]*vC for a,r in zip(b3,F3,strict=True)])
    W3 += [W2[7]*vC,R0,R0,R0]
    M0=[la,W,C(C(la)),W2]
    target0=[W,W2,V2,W3]
    B=[[R0]*10 for _ in range(10)]
    for j in range(9):
        J=tuple(range(max(6,j+1),10))
        row=lin([[M0[i][k]for k in J]for i in range(len(J))],
                 [a[j]for a in target0[:len(J)]])
        for k,a in zip(J,row,strict=True):B[k][j]=a
    assert all(right(a,B)==b for a,b in zip(M0,target0,strict=True))
    cols=[]
    for i in range(1,6):
        u=lin([a[6:]for a in M0],[-a[i]for a in M0])
        for j in range(i):
            p=[R0]*10;p[i]=R1;p[6:]=u
            cols.append((j,p))
    assert len(cols)==15
    hq=[ev(mean),ev(defect),q]
    V_s=[a-b for a,b in zip(q,ev([dot(r,sF)for r in D]),strict=True)]
    tests=[]
    for name,src in (("BBBB",W3),("CCBB",V2),("BBCB",C(W2)),("CCCB",C(C(C(la))))):
        tests.extend((src,a,target(f,name))for f,a in zip((mean,defect),hq[:2],strict=True))
        tests.append((src,q,R0))
    tests.append(([a*b for a,b in zip(la,q,strict=True)],V_s,R0))
    Cmat=[[d(a,p)*v[j]for j,p in cols]for a,v,t in tests]
    rhs=[t-d(right(a,B),v)for a,v,t in tests]
    Ip=(8,12,1,7,11,9,6,10,0)
    Jp=(4,9,13,1,10,2,0,11,5)
    vals=lin([[Cmat[i][j]for j in Jp]for i in Ip],[rhs[i]for i in Ip])
    assert all(d([r[j]for j in Jp],vals)==b for r,b in zip(Cmat,rhs,strict=True))
    for (j,p),a in zip([cols[i]for i in Jp],vals,strict=True):
        for i in range(10):B[i][j]+=a*p[i]
    assert all(B[i][j]==R0 for i in range(10)for j in range(i,10))
    assert all(right(a,B)==b for a,b in zip(M0,target0,strict=True))
    print("All 13 true high/centered linear equations exactly paid by nine guarded early taps",flush=True)
    def run(w,a=la):
        for u in w:a=right(a,B)if u=="B"else C(a)
        return a
    count=0
    for j in range(1,5):
        fs=(mean,defect)if j==4 else [[Z]*i+K3 for i in range(7-j)]
        for w in ("".join(a)+"B"for a in product("BC",repeat=j-1)):
            a=run(w)
            for f in fs:
                assert d(a,ev(f))==target(f,w),(w,j)
                count+=1
        for w in map("".join,product("BC",repeat=j)):
            if "B" in w:
                assert not d(run(w),q)
                count+=1
    Pq=ev(sqF)
    assert d(W,[u*u-v for u,v in zip(q,Pq,strict=True)])== -R(J1(sqF))
    assert not d(run("B",[a*b for a,b in zip(la,q,strict=True)]),V_s)
    count+=2
    assert count==76
    print("All 76 genuine sufficient old-source / centered-word / square tests exactly checked",flush=True)
    JC=[ev(integ(col))for col in zip(*D,strict=True)]
    EC=[ev(col)for col in zip(*D,strict=True)]
    A=[[R(a)for a in row]for row in A0]
    for i,u in enumerate(q):
        A.append([p[i]+R(k)*u-d(B[i],v)for p,k,v in zip(JC,chi,EC,strict=True)]+B[i][:i])
    b=[R0]*9+la
    b[0],b[7],b[8]=ls[0],ls[0]/2,ls[1]
    assert [sum(row,R0)for row in A][9:]==X
    assert [len(r)for r in A]==list(range(19))
    return A,b,B,q,gp
if __name__=="__main__":
    A,b,B,q,piv=freeze()
    doc={"radius":[x.pack()for x in Q],
         "A":[[v.pack()for v in row]for row in A],
         "b":[v.pack()for v in b],"q":[v.pack()for v in q]}
    g=gzip.compress((json.dumps(doc,separators=(",",":"))+"\n").encode(),mtime=0)
    out=here/"literal.json.gz"
    if "--emit" in sys.argv:
        out.write_bytes(g)
    else:
        assert out.read_bytes()==g
    print("Exact causal pivots, strict 19 physical rows, and deterministic literal algebraic tableau:",len(piv))
