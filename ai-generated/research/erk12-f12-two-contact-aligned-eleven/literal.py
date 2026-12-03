"""Original strict A,b construction and actual physical mode payments."""
from hashlib import sha256
from pathlib import Path
from os import environ
from itertools import combinations
from math import prod
import json
from flint import arb
from eq import I as prim,val,mul,nodal,card,dot,J
from bound import read,ar,O,Z,posguard

here=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",here.parent))

def I(p,x=O):return prim(p,x)
def pad(p,n):return p+[Z]*(n-len(p))
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def nz(t):
    assert 0 not in t,t
    return t
def zero(t):
    assert 0 in t and t.rad()<ar("1e-26"),t
def evalD(A,x):return [val(p,x)for p in zip(*A,strict=True)]
def intD(A,x):return [I(p,x)for p in zip(*A,strict=True)]
def extend(A,n):return [pad(p,n)for p in A]
def upd(D,p,q):return [[a+p[j]*v for a,v in zip(r,q,strict=True)]for j,r in enumerate(D)]
def rank(A):
    a=[list(r)for r in A];p=0
    for j in range(len(a[0])):
        k=[i for i in range(p,len(a))if 0 not in a[i][j]]
        if not k:continue
        k=max(k,key=lambda i:abs(float(a[i][j].mid())))
        a[p],a[k]=a[k],a[p]
        v=a[p][j]
        a[p]=[u/v for u in a[p]]
        for i in range(p+1,len(a)):
            v=a[i][j]
            a[i]=[u-v*b for u,b in zip(a[i],a[p],strict=True)]
        p+=1
        if p==len(a):break
    return p
def opening():
    for l in here.joinpath("prior.sha256").read_text().splitlines():
        h,n=l.split()
        p=here.parent/n
        if not p.is_dir():p=R/n
        m=(p/"MANIFEST.sha256").read_bytes()
        assert sha256(m).hexdigest()==h
        for r in m.decode().splitlines():
            g,f=r.split()
            assert sha256((p/f).read_bytes()).hexdigest()==g
    r=R/"erk11-fourteen-joint-positive-shifts"/"opening.json"
    b=r.read_bytes()
    assert sha256(b).hexdigest()=="cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8"
    d=json.loads(b)
    th=ar("5/2")
    def ev(data):
        n,q=[val(list(map(ar,s)),th)for s in data]
        return n/nz(q)
    for q in d["pivots"]:nz(ev(q))
    return [[ev(u)/th for u in row]for row in d["A"]],[[th**j*ev(u)for u in row]for j,row in enumerate(d["Pi"])]

def front(x,y,g):
    A,D8=opening()
    s=ar("4/5");h=ar("1/2")
    a,b,u=ar("1/27"),ar("2/27"),ar("32/405")
    a2=(s*b-u)/nz(s*a-b)
    P=nodal([Z,Z,O,O,s,a2])
    P=[i*a for i,a in enumerate(P)if i]
    P=[u/nz(val(P,s))for u in P]
    A.append(intD(D8,s))
    cc=[-v for v in evalD(D8,s)]+[O]
    D9=upd(extend(D8,9)+[[Z]*9],P,cc)
    f0,f1=pad(g["h0"],6),g["h1"]
    vx=[val(p,x)for p in (f0,f1)]
    vy=[val(p,y)for p in (f0,f1)]
    den=nz(det(vx,vy))
    hx=[(vy[1]*p-vy[0]*q)/den for p,q in zip(f0,f1,strict=True)]
    hy=[(-vx[1]*p+vx[0]*q)/den for p,q in zip(f0,f1,strict=True)]
    qx=[-u for u in evalD(D9,x)]+[O,Z]
    qy=[-u for u in evalD(D9,y)]+[Z,O]
    A.extend([intD(D9,x),[u+g["tap"]*v for u,v in zip(intD(D9,y)+[Z],qx[:-1],strict=True)]])
    D11=upd(upd(extend(D9,11),hx,qx),hy,qy)
    A.append(intD(D11,h))
    Q=[pad(qx,12),pad(qy,12),[-v for v in evalD(D11,h)]+[O]]
    P3=[v/nz(g["P3v"])for v in g["poly3"]]
    D=upd(extend(D11,12)+[[Z]*12],P3,Q[2])
    old=g["old"]
    mu=[[I(hx,c)-(i==3)*g["tap"],I(hy,c),I(P3,c)]
            for i,c in enumerate(old[1:5])]
    posguard([det(a[:2],b[:2])for a,b in combinations(mu,2)])
    for j,c in zip((0,7,8,9,10,11),old,strict=True):
        zero(sum(A[j])-c)
        w=mu[(7,8,9,10).index(j)] if j not in (0,11) else [Z]*3
        for i,t in enumerate(evalD(D,c)):zero(t-int(i==j))
        for i,(a,b)in enumerate(zip(intD(D,c),pad(A[j],12),strict=True)):
            zero(a-b-dot(w,[r[i]for r in Q]))
    u=[val(g["q"],c)for c in [x,y]]
    for m,c in zip(mu,old[1:5],strict=True):
        zero(dot(m[:2],u)+c*val(J(O),c))
    v=[val(g["h0"],c)for c in [x,y]]
    for m,b in zip(mu,g["mub"],strict=True):
        zero(dot(m[:2],v)-b)
    return A,D11,D,mu,Q,P3

def build(emit=False):
    (x,y,c,d0),g=read()
    A,D11,D,mu,Q,P3=front(x,y,g)
    old,off=g["old"],g["off"]
    raw=off+[ar("1/2"),O]
    lam=g["masses"][6:]+[ar("1/5"),ar("1/7")]
    posguard(lam)
    b0=g["masses"][:6]
    b0[1]-=lam[-1];b0[-1]-=lam[-2]
    for k in range(12):
        zero(dot(b0,[c**k for c in old])+dot(lam,[c**k for c in raw])-O/(k+1))
    active=off+[O]
    Ca=[card(active,i)for i in range(6)]
    G=[]
    for p in range(3):
        a=[sum(w*m[p]*val(f,c)for w,m,c in zip(b0[1:5],mu,old[1:5],strict=True))/l
           for l,f in zip(lam[:5]+lam[-1:],Ca,strict=True)]
        G.append(a[:5]+[Z,a[-1]])
        for m in range(6):
            zero(dot(lam,[c**m*v for c,v in zip(raw,G[-1],strict=True)])-
                 sum(w*c**m*U[p]for w,c,U in zip(b0[1:5],old[1:5],mu,strict=True)))
    K=nodal(old)
    Cs=[card(old,j)for j in range(1,5)]
    def src(m,p):
        return [c**m*v+sum(s**m*u[p]*val(f,c)for s,u,f in zip(old[1:5],mu,Cs,strict=True))
                        for c,v in zip(raw,G[p],strict=True)]
    E7=[[val(K,c)for c in raw]]+[src(0,p)for p in (0,1)]
    E8=E7+[[c*val(K,c)for c in raw]]+[src(1,p)for p in (0,1)]
    E7off=[r[:5]for r in E7]
    E8off=[r[:5]for r in E8]
    assert rank(E7off)==2 and rank(E8off)==4
    assert rank(E8)==5
    T=[1-c for c in raw]
    M=g["M"]
    B=[[M[j][i]*lam[i]*(1-raw[5])/lam[j]for i in range(j)]for j in range(7)]
    row=lambda w:[sum(w[j]*B[j][i]for j in range(i+1,7))for i in range(7)]
    def mv(k):return [l*t**k for l,t in zip(lam,T,strict=True)]
    def sub(a,b,c):return [x-y/c for x,y in zip(a,b,strict=True)]
    for v in sub(row(lam),mv(1),1):zero(v)
    d=sub(row(mv(1)),mv(2),2)
    for i,v in enumerate(d):zero(v+(i==5)*lam[i]*T[i]**2/2)
    dB=row(d)
    e=sub(row(mv(2)),mv(3),3)
    f=sub(row(mv(3)),mv(4),4)
    for w in (dB,e):
        for r in E8+[src(0,2)]:zero(dot(w,r))
    for w in (row(dB),f,row(e)):
        for r in E7:zero(dot(w,r))
    for i,c in enumerate(raw):
        U=[I(f,c)-sum(B[i][j]*val(f,raw[j])for j in range(i))+
                 sum(G[k][i]*Q[k][j]for k in range(3))
                 for j,f in enumerate(zip(*D,strict=True))]
        A.append(U+B[i])
        zero(sum(A[-1])-c)
    b=[Z]*12
    for i,c in zip((0,7,8,9,10,11),b0,strict=True):b[i]=c
    b+=lam
    assert [len(r)for r in A]==list(range(19))
    assert all(any(0 not in v-w for v,w in zip(A[i],pad(A[j],i),strict=True))
               for i in range(19)for j in range(i))
    if emit:
        print("literal 19 distinct strictly chronological rows; raw clocks",*[c.str(14)for c in raw])
        print("canonical first, pure honest-contact second, ordinary scalar degree eleven, 18 true pure tests")
        print("actual offsite eligible ranks 2/4, full size-eight rank 5, independent original third unary condition")
        print("both third-cost and all needed fourth-cost cascade rows checked on the actual source frames")
    return A,b,(D11,D,old,Q,P3)
if __name__=="__main__":build(True)
