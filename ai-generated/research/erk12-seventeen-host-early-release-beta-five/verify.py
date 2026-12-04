"""Original 17/11 seed ancestry veto and constructive width-14 fifth-Beta release."""
from pathlib import Path
from os import environ
from hashlib import sha256
from functools import lru_cache
from math import prod,factorial
from flint import arb,arb_mat,arb_poly,fmpq,ctx
import sys
here=Path(__file__).resolve().parent
repo=Path(environ.get('RK_RESEARCH_DIR',here.parent))
base=repo/'erk11-seventeen-double-real'
mb=(base/'manifest.sha256').read_bytes()
assert sha256(mb).hexdigest()=='893039d30eb9e9d76f65242b320223f9618d20bcd3d0d0e86353164b9b8ff416'
for l in mb.decode().splitlines():
    q,p=l.split();assert sha256((base/p).read_bytes()).hexdigest()==q
sys.path.insert(0,str(base))
from certify import run,Q,U
from finish import build
ctx.prec=1100
Z,O=arb(0),arb(1)
def emb(a):return arb(fmpq(a.lo+a.hi,2*U),fmpq(a.hi-a.lo,2*U))
def rational(a,b=1):return arb(fmpq(a,b))
def beta(d,m):return rational(factorial(d),factorial(d+m+1))
def fun(p,m):return sum((a*beta(k,m)for k,a in enumerate(p.coeffs())),Z)
def nodes(xs):return prod((arb_poly([-x,1])for x in xs),start=arb_poly([1]))
def ev(r,s):return sum((x*y for x,y in zip(r,s,strict=True)),Z)
def ck(x):assert 0 in x and x.rad()<arb('1e-31'),x
def clip():
    root=run();AI,bI,prefixI,src=build(root,Q)
    A=[[emb(v)for v in row]for row in AI];b=list(map(emb,bI))
    S2,GI,gm,gap,hm,_,_=src
    return A,b,arb_poly(list(map(emb,GI))),emb(gap),[[emb(v)for v in p[2]]for p in prefixI]
T=[(1,())]
def grow(n,j):
    if n==0:yield ()
    for i in range(j,len(T)):
        k,t=T[i]
        if k>n:break
        for r in grow(n-k,i):yield (t,)+r
for n in range(2,13):T.extend((n,w)for w in list(grow(n-1,0)))
@lru_cache(None)
def size(t):return 1+sum(size(c)for c in t)
def engine(A):
    @lru_cache(None)
    def phi(t):
        children=[vert(c)for c in t]
        return [prod((f[i]for f in children),start=O)for i in range(len(A))]
    @lru_cache(None)
    def vert(t):
        f=phi(t);return [size(t)*ev(a,f[:i])for i,a in enumerate(A)]
    return phi,vert
# Canonical multiset enumeration IDs, chosen as separated rank minors. The ids
# are only a compact description of the actual rooted inputs, not assumptions.
GOOD={
  14:[0,84,16,7,1,79,3,56,64,2,51,40,4,11],
  15:[0,199,179,7,1,194,183,3,132,2,64,56,171,151,16],
  16:[0,480,179,7,1,465,485,314,3,418,469,64,2,171,309,247],
  17:[0,1188,179,1033,7,1184,1,771,1137,3,465,1199,766,2,64,1204,704,600],
}
def aliases(A,th):
    phi,_=engine(A)
    for n in (14,15,16,17):
        m=19-n;k=12-m
        v=n-1 if n<17 else n
        if n<17:
            assert len(th[n-14])==n
            ck(th[n-14][-1]-O)
            for d,t in T:
                if d>k:break
                ck(ev(th[n-14],phi(t)[:n]))
        aa=[]
        for j in GOOD[n]:
            d,t=T[j];assert d<=k
            aa.append(phi(t)[:v]+[beta(d-1,m)])
        dd=arb_mat(aa).det()
        assert abs(dd)>arb('1e-25')
        print('unchanged prefix',n,'plus',m,'arbitrary rows: nominal target minor',dd.str(12))
def released(A,G,s):
    A=[r[:] for r in A[:13]]
    idx=[0,6,7,8,9,10,11,12]
    c=[sum(A[i],Z) for i in idx]
    u=c[-1];x=rational(2,5);delta=rational(1,3)
    assert min(abs(a-b).lower()for i,a in enumerate(c+[x])for b in (c+[x])[:i])>arb('.02')
    fp=(arb_poly([-u,1])*G)
    pq=-fun(G,6)/s
    qx=-fun(fp,5)/((x-u)*delta)
    qu=-(fun(G,5)+delta*qx)/s
    assert abs(qx)>arb('1e-5')
    def lam(M,xs,withheld,m):
        s=[Z]*len(A)
        for i,t in enumerate(xs):
            P=nodes(xs[:i]+xs[i+1:]);P=P*(1/P(t))
            s[idx[i]]=fun(P,m)-sum((weight*P(a)for a,weight in withheld),Z)
        return s
    p=lam(6,c[:-1],[(u,pq)],6); p[idx[-1]]=pq
    q=lam(5,c[:-1],[(u,qu),(x,qx)],5); q[idx[-1]]=qu
    row=[(p[j]-sum((q[i]*A[i][j]for i in range(j+1,13)),Z))/qx for j in range(13)]
    A.append(row);q.append(qx)
    ck(sum(row,Z)-x)
    phi,_=engine(A)
    for d,t in T:
        if d>7:break
        ck(ev(q,phi(t))-beta(d-1,5))
        if d<=6:ck(ev(p,phi(t)[:-1])-beta(d-1,6))
    for j in range(2):ck(sum((q[i]*(G(t)+(s if i==12 else delta if i==13 else Z))*t**j
                             for i,t in zip(idx+[13],c+[x])),Z))
    print('strict released row 14 at 2/5, fifth-Beta weight',qx.str(15),'old split mass at u',qu.str(15))
    print('all 37 original size-at-most-six sixth-Beta reads on thirteen and all 85 fifth-Beta reads on fourteen checked')
    return A,q,p
if __name__=='__main__':
    A,b,G,s,th=clip()
    if GOOD:aliases(A,th)
    released(A,G,s)
