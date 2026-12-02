"""Exact direct F11 rank-one prescription and nested real scalar isolators."""
from hashlib import sha256
from functools import lru_cache
from math import prod
from os import environ
from pathlib import Path
import json
import sys
from flint import arb,ctx,fmpq

W=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",W.parent))
F=Path(environ.get("F11_FORWARD_DIR",R/"erk12-f11-real-dense-six-three-contacts"))
L=R/"erk12-f9-two-independent-sixth-means"/"literal.json"
for k,s in [("model.py","deaaa444a303d313f5f0e9a6c0a309e04cedf116f11ca0b89312dd6e38a12e16"),
              ("profiles.py","a6c430b72a4b419ed5b44488d943c29b11f4e9a5028e8757828da1024f7fc9f8")]:
    assert sha256((F/k).read_bytes()).hexdigest()==s
input_bytes=L.read_bytes()
assert sha256(input_bytes).hexdigest()=="92b72bfeb31eb31a0376d543f5d0a65702dc560723d823b5481a62f542f43ab7"
sys.path.insert(0,str(F))
from model import ev,prim,div,dot
from profiles import density,graft,multisets,rank_lower,size

ctx.prec=800
Z,O=arb(0),arb(1)
def pad(p,n):return p+[Z]*(n-len(p))
def pmul(a,b):
    q=[Z]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):q[i+j]+=x*y
    return q
def psub(a,b):
    n=max(len(a),len(b))
    return [x-y for x,y in zip(pad(a,n),pad(b,n),strict=True)]
def smul(a,z):return [z*x for x in a]
def ip(a):return [Z]+[x/(k+1)for k,x in enumerate(a)]
def dp(a):return [k*a[k]for k in range(1,len(a))]
def dil(a,z):return [v*z**k for k,v in enumerate(a)]
def checkzero(z):
    assert 0 in z and z.rad()<fmpq(1,10**33)
def quotient(p,zeros):
    q=p[:]
    for z in zeros:
        a=[Z]*(len(q)-1)
        for j in reversed(range(len(a))):a[j]=q[j+1]+(z*a[j+1] if j+1<len(a) else Z)
        checkzero(q[0]+z*a[0]);q=a
    return q
def box(a,b):return arb((a+b)/2,(b-a)/2)
def isolate(poly,lo,hi,digits):
    """Opposite endpoint signs and uniform derivative, then exact dyadic refinement."""
    u,v=fmpq(lo),fmpq(hi)
    der=ev(dp(poly),box(u,v))
    assert 0 not in der
    sig=1 if der>0 else -1
    assert sig*ev(poly,arb(u))<0<sig*ev(poly,arb(v))
    limit=fmpq(1,10**digits)
    while v-u>limit:
        m=(u+v)/2;q=sig*ev(poly,arb(m))
        assert 0 not in q
        if q>0:v=m
        else:u=m
    t=box(u,v)
    assert 0 in ev(poly,t)
    return t

def solve(M,b):
    R=[list(r)+[s]for r,s in zip(M,b,strict=True)]
    n=len(R)
    for k in range(n):
        ids=[i for i in range(k,n)if 0 not in R[i][k]]
        assert ids
        i=max(ids,key=lambda i:abs(float(R[i][k].mid())))
        R[k],R[i]=R[i],R[k]; piv=R[k][k]
        R[k]=[div(v,piv)for v in R[k]]
        for j in range(n):
            if j==k:continue
            w=R[j][k]
            R[j]=[x-w*y for x,y in zip(R[j],R[k],strict=True)]
    return [r[-1]for r in R]

K3=[Z,arb(2),arb(-3),O]
HA=pmul(K3,[arb(-4),arb(9)])
HB=pmul(K3,[arb(128),arb(-300),arb(45)])
JA,JB=ip(HA),ip(HB)
G=[arb(x) for x in [-1,20,-120,300,-330,132]]
for k in range(5):
    checkzero(sum((G[i]*(arb(1)/(i+k+2)-arb(1)/(i+k+3)) for i in range(6)),Z))
checkzero(ev(JA,O)-fmpq(1,20))
checkzero(ev(JB,O))
checkzero(ev(JA,arb(2))+fmpq(12,5))
checkzero(ev(JB,arb(2))-56)
x=arb(72)/15-arb(8)*arb(21).sqrt()/15
checkzero(ev(JB,x))
hx0,hx1=ev(HA,x),ev(HB,x)
assert 0 not in hx1
g=psub(smul(HA,hx1),smul(HB,hx0));Jg=ip(g)
sx=div(ev(JA,x),ev(JA,O))
rpoly=psub(smul(dil(G,x),x),smul(G,sx))
rho=isolate(rpoly,"25169/100000","25170/100000",125)
gr=ev(G,rho)
assert 0 not in gr
ypoly=psub(smul(Jg,gr),smul([Z]+dil(G,rho),ev(Jg,O)))

def clock_choice(i):
    y=isolate(ypoly,*(("48482/100000","48483/100000")if i==0 else
                     ("249437/100000","249438/100000")),100)
    assert all(0 not in y-z for z in (Z,O,arb(2),x))
    assert all(0<rho*z<1 for z in (O,x,y))
    sy=div(ev(Jg,y),ev(Jg,O))
    K4=pmul(pmul([Z,O],[-O,O]),pmul([-x,O],[-y,O]))
    Jbasis=[ip([Z]*j+K4)for j in range(3)]
    vals=[O,sx,sy]
    d=pmul(K4,solve([[ev(q,z)for q in Jbasis]for z in (O,x,y)],vals))
    JD=ip(d)
    assert 0 not in d[-1] and 0 not in ev(d,arb(2))
    for z,v in zip((O,x,y),vals,strict=True):
        checkzero(ev(JD,z)-v)
        checkzero(z*ev(G,rho*z)+(-gr)*v)
    # Last required genuine regular clock: Jd(X)+kappa X G(rho X).
    terminal=psub(JD,smul([Z]+dil(G,rho),div(O,gr)))
    E=quotient(terminal,[Z,O,x,y])
    w=isolate(E,*(("249819/100000","249820/100000")if i==0 else
                   ("247784/100000","247785/100000")),63)
    assert 0<rho*w<1 and all(0 not in w-z for z in (Z,O,x,y,arb(2)))
    assert 0 not in ev(d,w)
    return y,d,w

def build(i):
    y,d,w=clock_choice(i)
    old=json.loads(input_bytes)
    A=[[2*arb(fmpq(v))for v in r]for r in old["A"]]
    D=[[arb(fmpq(v))/2**j for v in r]for j,r in enumerate(old["D"])]
    a,b=ev(HA,y),ev(HB,y)
    det=hx0*b-hx1*a
    px0=smul(psub(smul(HA,b),smul(HB,a)),div(O,det))
    py0=smul(psub(smul(HB,hx0),smul(HA,hx1)),div(O,det))
    px=psub(px0,smul(d,prim(px0,O)));py=psub(py0,smul(d,prim(py0,O)))
    for z,p in [(x,px),(x,py),(y,py),(O,px),(O,py)]:checkzero(prim(p,z))
    Dcol=list(zip(*D,strict=True))
    qx=[-ev(p,x)for p in Dcol]+[O,Z];qy=[-ev(p,y)for p in Dcol]+[Z,O]
    A.append([prim(p,x)for p in Dcol])
    u=prim(px,y)
    A.append([v+u*w0 for v,w0 in zip([prim(p,y)for p in Dcol]+[Z],qx[:10],strict=True)])
    def apply(a,b):
        return [[v+v0*aa+v1*bb for v,aa,bb in zip(pad(r,11),qx,qy,strict=True)]
                for r,v0,v1 in zip(D+[[Z]*9]*(len(a)-len(D)),a,b,strict=True)]
    Dstar=apply(px,py)
    Ddense=apply(pad(px0,6),pad(py0,6))
    C=list(map(sum,A))
    assert [len(r)for r in A]==list(range(11))
    P=[pad(r,11)for r in A]
    assert all(any(0 not in a-b for a,b in zip(P[j],P[k],strict=True))
               for j in range(11) for k in range(j))
    for j in (0,7,9,10):
        for k,p in enumerate(zip(*Dstar,strict=True)):
            checkzero(ev(p,C[j])-int(j==k));checkzero(prim(p,C[j])-P[j][k])
    for j in (0,7,8,9,10):
        for k,p in enumerate(zip(*Ddense,strict=True)):
            checkzero(ev(p,C[j])-int(j==k))
    return A,Dstar,Ddense,C,d,y,w

def literal(cat,i,kind):
    A,D,Ddense,C,d,y,w=build(i)
    if kind=="leaf graft":
        @lru_cache(None)
        def physical(t):
            p=[(size(u),physical(u))for u in t]
            return [prod((k*sum((tap*v[j]for j,tap in enumerate(r)),Z)for k,v in p),
                         start=O)for r in A]
        scale=lambda t:O
    else:
        @lru_cache(None)
        def physical(t):
            p=[physical(u)for u in t]
            return [prod((dot(r,v[:j])for v in p),start=O)for j,r in enumerate(A)]
        scale=lambda t:arb(size(t))/density(t)
    def src(t,M):
        n=size(t)
        p=pad([-dot(row,physical(t))for row in M],max(n,len(M)))
        p[n-1]+=scale(t)
        return p
    for layer in cat[1:7]:
        for t in layer:
            for z in src(t,Ddense):checkzero(z)
            if size(t)<=5:
                for z in src(t,D):checkzero(z)
    assert rank_lower([physical(t)for L in cat[1:7]for t in L])==11
    Q=[]
    for t in cat[6]:
        h=src(t,D)
        p=prim(h,O)
        for u,v in zip(h,d,strict=True):checkzero(u-p*v)
        Q.append(quotient(h,[Z,O,x,y]))
    assert rank_lower(Q)==1
    E=[t for t in cat[7]if all(size(u)<=5 for u in t)]
    H=[quotient(src(t,Ddense),[Z,O,arb(2),x,y])for t in E]
    assert len(E)==28 and rank_lower(H)==2
    Q+= [quotient(src(t,D),[Z,O,x,y])for t in E]
    assert rank_lower(Q)==3
    for n in range(8,12):
        Q.append(quotient(src(((),)*(n-1),D),[Z,O,x,y]))
        assert rank_lower([pad(p,n-4)for p in Q])==n-4
    print(kind,"branch",i,": 11 strict rows, actual dense-six auxiliary, 4 D' folds, H6 rank 1 and row source ranks 3..7")
if __name__=="__main__":
    for i in (0,1):
        y,d,w=clock_choice(i)
        print("nested 3 root guards",i,"rho, y, terminal X",*[u.str(14)for u in (rho,y,rho*w)])
    for tag,gen in [("leaf graft",graft),("root multiset",multisets)]:
        for i in (0,1):literal(gen(7),i,tag)
