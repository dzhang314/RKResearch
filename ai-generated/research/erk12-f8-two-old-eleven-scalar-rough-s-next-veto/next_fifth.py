"""Original first-unshared fifth compatibility of the rank-two r escape."""
from pathlib import Path
from hashlib import sha256
import os,sys
base=Path(os.environ.get("RK_FIFTH_RANKLOSS",str(Path(__file__).resolve().parent.parent/"erk12-f8-two-old-eleven-scalar-rough-s-fifth-rankloss")))
assert sha256((base/"MANIFEST.sha256").read_bytes()).hexdigest()=="ed742b3e6dd1445baa216eac377b4903fb9a533b4025ebe20bb0ec8bd89f6a2e"
for l in (base/"MANIFEST.sha256").read_text().splitlines():
    h,p=l.split()
    assert sha256((base/p).read_bytes()).hexdigest()==h
sys.path.insert(0,str(base))
from math import prod
from fifth import build
from polys import ar

def setup(F,Y,g,eta):
    o,z=F(1),F(0)
    p=Y[0];y=[v/p for v in Y];a=y[5]
    F4,d=build(F,Y,g,z,z,eta=eta)
    D=lambda x:x*(x-1)
    f5=lambda x:x**4/4-x**5/5
    G=d['G'];G0=d['gamma']
    lag=lambda j,x,n:prod((x-v)/(Y[j]-v)for i,v in enumerate(Y[:n])if i!=j)
    de=[g[0]*lag(0,Y[i],3)/g[i]for i in range(len(Y))]
    A=d['arr']
    real_supp=[[1],[],[1],[1,2],[1,2,3]]
    j3=[sum(v*(de[j]-y[j])for j,v in zip(l,gg))+y[i]**2/2 for i,(gg,l) in enumerate(zip(G0,real_supp))]
    B=[v[:2]+[v3]for v,v3 in zip(d['vals'],j3)]
    rows=[[y[j]*D(y[j]),D(y[j]),G[j],y[j]**2*D(y[j]),y[j]*G[j],de[j]-y[j]]for j in range(1,5)]
    M=[list(r)for r in zip(*rows)]
    def rhs(i):
        b4=[y[i]**3/3-y[i]**4/4,y[i]**2/2-y[i]**3/3,z]
        b5=[f5(y[i]),z,y[i]**2/2]
        dst=[]
        for data,n,L in [(A,3,b4),(B,4,b5)]:
            dst.extend(sum(g[j]*lag(j,Y[i],n)*data[j][k]for j in range(n))/g[i]-c for k,c in enumerate(L))
        return dst
    return rhs,M,dict(e4=A,e5=B,j3=j3,y=y,G=G)
if __name__=="__main__":
    from ranktwo import Y,g,q,R,det
    from itertools import combinations
    rhs,M,d=setup(R,Y[:9],g[:9],q)
    pivot=next(k for k in (3,4,5)if 0 not in det(M[:3]+[M[k]]))
    pp=[*M[:3],M[pivot]]
    print("actual 6×4 recipient matrix, paid low pivot rank four; fourth |det|",abs(det(pp)).str(12,radius=False),pivot)
    for j in range(5,9):
        r=rhs(j)
        out=[det([f+[r[i]]for i,f in enumerate(M)if i in (0,1,2,pivot,k)])for k in (3,4,5)if k!=pivot]
        assert all(0 not in x for x in out)
        print("true candidate",j,*(x.str(12,radius=False)for x in out))
