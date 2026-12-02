"""Physical one-restored-cubic head labels and independent source rank audits."""
from hashlib import sha256
from functools import lru_cache
from itertools import product
from math import prod
from os import environ
from pathlib import Path
import sys
from flint import arb, fmpq

W=Path(__file__).resolve().parent
F=Path(environ.get("F11_FORWARD_DIR",W.parent/"erk12-f11-real-dense-six-three-contacts"))
for k,sha in [("model.py","deaaa444a303d313f5f0e9a6c0a309e04cedf116f11ca0b89312dd6e38a12e16"),
              ("profiles.py","a6c430b72a4b419ed5b44488d943c29b11f4e9a5028e8757828da1024f7fc9f8")]:
    assert sha256((F/k).read_bytes()).hexdigest()==sha
sys.path.insert(0,str(F))
from model import build,div,dot,ev,prim
from profiles import density,graft,multisets,rank_lower,size

Z=arb(0)
def checkzero(z): assert 0 in z and z.rad()<fmpq(1,10**55)
def pad(p,n): return p+[Z]*(n-len(p))
def pmul(a,b):
    p=[Z]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):p[i+j]+=u*v
    return p

def quotient(p,zeros):
    q=p[:]
    for z in zeros:
        a=[Z]*(len(q)-1)
        for j in reversed(range(len(a))):a[j]=q[j+1]+(z*a[j+1] if j+1<len(a) else Z)
        checkzero(q[0]+z*a[0]);q=a
    return q

def make(i,sign,restore):
    A,D,C=build(i,sign)
    A0,A1=7,8
    x,y=C[9:]
    assert restore in (A0,A1)
    other=A1 if restore==A0 else A0
    a,b=C[restore],C[other]
    E=[x,y,arb(0),a]
    S=[arb(1)]
    for z in E[:3]:
        p=[-z,arb(1)]
        S=pmul(S,pmul(p,p))
    va=ev(S,a);pa=ev([j*S[j] for j in range(1,len(S))],a)
    z=a+div(va,pa)
    W=pmul(S,[-z,arb(1)])
    wa=ev(W,a)
    d=[div(j*W[j],wa) for j in range(1,len(W))]
    assert 0 not in d[-1] and 0 not in ev(d,b)
    for z in E: checkzero(ev(d,z))
    for z in E[:3]:checkzero(prim(d,z))
    checkzero(prim(d,a)-1)
    def miss(j):
        return [u-prim(p,C[j]) for u,p in zip(pad(A[j],11),zip(*D,strict=True),strict=True)]
    chi,psi=miss(restore),miss(other)
    DN=[[u+w*v for u,v in zip(p,chi,strict=True)] for p,w in zip(D+[[Z]*11],d,strict=True)]
    for j in [0,restore,9,10]:
        for k,p in enumerate(zip(*DN,strict=True)):
            checkzero(ev(p,C[j])-int(k==j))
            checkzero(prim(p,C[j])-pad(A[j],11)[k])
    return A,D,DN,C,chi,psi,d,E,b

def run(cat,kind,i,sign,restore):
    A,D,DN,C,chi,psi,d,zeros,b=make(i,sign,restore)
    if kind=="leaf graft":
        @lru_cache(None)
        def physical(t):
            p=[(size(u),physical(u)) for u in t]
            return [prod((k*sum((u*v[j] for j,u in enumerate(r)),Z) for k,v in p),start=arb(1))
                    for r in A]
        scale=lambda t:arb(1)
    else:
        @lru_cache(None)
        def physical(t):
            p=[physical(u) for u in t]
            return [prod((dot(r,v[:i]) for v in p),start=arb(1)) for i,r in enumerate(A)]
        scale=lambda t:arb(size(t))/density(t)
    def src(t,M):
        n=size(t);p=pad([-dot(p,physical(t)) for p in M],max(len(M),n))
        p[n-1]+=scale(t)
        return p
    for k in range(1,6):
        for t in cat[k]:
            for z in (dot(chi,physical(t)),dot(psi,physical(t)),*src(t,DN)):checkzero(z)
    reads=[[dot(f,physical(t)) for f in (chi,psi)] for t in cat[6]]
    assert rank_lower(reads)==2
    Q=[]
    for t,(a,b0) in zip(cat[6],reads,strict=True):
        h=src(t,DN)
        for u,v in zip(h,d,strict=True):checkzero(u+a*v)
        Q.append(quotient(h,zeros))
    assert rank_lower(Q)==1
    base=[t for t in cat[7] if all(size(u)<=5 for u in t)]
    assert len(base)==28
    core=[quotient(src(t,D),zeros+[b]) for t in base]
    assert rank_lower(core)==2
    Q+= [quotient(src(t,DN),zeros) for t in base]
    assert rank_lower(Q)==3
    # One original bush at each next grade adds a genuine leading coefficient.
    for n in range(8,12):
        Q.append(quotient(src(((),)*(n-1),DN),zeros))
        assert rank_lower([pad(r,n-4) for r in Q])==n-4
    print("fibre",i,sign,"restored row",restore+1,kind,": 4 physical folds, ranks chi=2, H6=1, safe H7=2, union 3..7")

if __name__=="__main__":
    for kind,gen in [("leaf graft",graft),("root multiset",multisets)]:
        cat=gen(7)
        for i,sign,restore in product(range(2),(-1,1),(7,8)):
            run(cat,kind,i,sign,restore)
