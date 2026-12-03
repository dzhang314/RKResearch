"""Literal signed physical head, raw mesh and non-pure second adjoint."""
from pathlib import Path
from os import environ
from hashlib import sha256
from itertools import combinations
from flint import arb
from bound import read,ar,Z,O
from formula import nodal,val,I,det,dot,J5

PTH=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",PTH.parent))

def pad(a,n):
    a=list(a)
    assert len(a)<=n
    return a+[Z]*(n-len(a))
def e(D,c):return [val(p,c)for p in zip(*D,strict=True)]
def integ(D,c):return [I(p,c)for p in zip(*D,strict=True)]
def extend(D,n):return [pad(a,n)for a in D]
def update(D,h,v):return [[a+h[j]*b for a,b in zip(r,v,strict=True)]for j,r in enumerate(D)]
def nz(a):
    assert 0 not in a,a
    return a
def zero(u,lim="1e-18"):
    u=arb(u)
    assert 0 in u and u.rad()<ar(lim),u
def nzero(u):return bool(nz(u) is not None)

def rank(rows):
    a=[list(r)for r in rows];p=0
    for j in range(len(a[0])):
        q=[i for i in range(p,len(a))if 0 not in a[i][j]]
        if not q:continue
        k=max(q,key=lambda i:abs(float(a[i][j].mid())))
        a[p],a[k]=a[k],a[p]
        pivot=a[p][j]
        a[p]=[u/pivot for u in a[p]]
        for i in range(p+1,len(a)):
            v=a[i][j]
            a[i]=[u-v*w for u,w in zip(a[i],a[p],strict=True)]
        p+=1
        if p==len(a):break
    return p

def read_open():
    name="erk12-f9-free-sigma-quadratic-projection"
    p=R/name;m=(p/"MANIFEST.sha256").read_bytes()
    assert sha256(m).hexdigest()=="17abe7dfee09a9223fa966f86928273a25056b0eb3e2026d157066f135dc3204"
    for line in m.decode().splitlines():
        hh,n=line.split()
        assert sha256((p/n).read_bytes()).hexdigest()==hh
    src=R/"erk11-fourteen-joint-positive-shifts"/"opening.json"
    q=src.read_bytes()
    assert sha256(q).hexdigest()=="cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8"
    import json
    d=json.loads(q)
    theta=ar("5/2")
    def ev(v):
        a,b=[val(list(map(ar,p)),theta)for p in v]
        return a/nz(b)
    assert all(0 not in ev(x)for x in d["pivots"])
    A=[[ev(u)/theta for u in row]for row in d["A"]]
    D=[[theta**j*ev(u)for u in row]for j,row in enumerate(d["Pi"])]
    return A,D

OLDIDX=(0,7,8,9,10,11,12)
def front(emit=False):
    (s,z,x,ee),g=read()
    y,h=g["y"],g["h"]
    A,D8=read_open()
    p=nodal([Z,Z,O,O,s,g["sig_release"]])
    p=[(j+1)*v for j,v in enumerate(p[1:])]
    p=[v/nz(val(p,s))for v in p]
    A.append(integ(D8,s))
    q=[-v for v in e(D8,s)]+[O]
    D9=update(extend(D8,9)+[[Z]*9],p,q)
    f,g0=g["H"]; vx,vy=g["ex"],g["ey"]
    den=nz(det(vx,vy))
    hx=[(vy[1]*a-vy[0]*b)/den for a,b in zip(f,g0,strict=True)]
    hy=[(-vx[1]*a+vx[0]*b)/den for a,b in zip(f,g0,strict=True)]
    qx=[-v for v in e(D9,x)]+[O,Z]
    qy=[-v for v in e(D9,y)]+[Z,O]
    A.extend([integ(D9,x),[a+g["tap"]*b for a,b in zip(integ(D9,y)+[Z],qx[:-1],strict=True)]])
    D11=update(update(extend(D9,11),hx,qx),hy,qy)
    D11=[[v/z**j for v in r]for j,r in enumerate(D11)]
    A=[[z*v for v in r]for r in A]
    A.append(integ(D11,h))
    q12=[-v for v in e(D11,h)]+[O]
    p12=[v/(nz(val(g["P12"],h/z))*z**j)for j,v in enumerate(g["P12"])]
    D12=update(extend(D11,12)+[[Z]*12],p12,q12)
    A.append(integ(D12,ee))
    q13=[-v for v in e(D12,ee)]+[O]
    old=g["old"]
    K6=nodal(old[:-1])
    p13=[v/nz(val(K6,ee))for v in K6]
    D13=update(extend(D12,13),p13,q13)
    q=[pad(qx,13),pad(qy,13),pad(q12,13),q13]
    mu=[[z*I(hx,t)-(i==3)*z*g["tap"],z*I(hy,t),I(p12,t*z),I(p13,t*z)]
        for i,t in enumerate((O,s,x,y))]
    mu=[[Z]*4]+mu+[[Z,Z,Z,I(p13,h)],[Z]*4]
    for i,c,v in zip(OLDIDX,old,mu,strict=True):
        zero(sum(A[i])-c)
        for j,d in enumerate(e(D13,c)):zero(d-int(i==j))
        for j,(a,b) in enumerate(zip(integ(D13,c),pad(A[i],13),strict=True)):
            zero(a-b-dot(v,[r[j]for r in q]))
    assert len(D13)==7 and [len(r)for r in A]==list(range(13))
    assert all(any(0 not in u-v for u,v in zip(A[i],pad(A[j],i),strict=True))
               for i in range(13)for j in range(i))
    assert all(0 not in det(a[:2],b[:2])for a,b in combinations(mu[1:5],2))
    invisible=[dot(v,g["c"])for v in (g["ex"],g["ey"])]
    delay=[dot(v,g["m"])/nz(val(g["P12"],h/z))for v in (g["ex"],g["ey"])]
    for row,c in zip(mu,old,strict=True):
        zero(dot(row[:2],invisible)+c*val(J5(O),c))
        zero(dot(row[:2],delay)-row[2])
    assert rank(mu)==3 and 0 not in mu[-2][-1]
    assert 0 not in det(mu[1][:2],mu[2][:2])
    if emit:
        print("literal thirteen distinct strict rows; seven separately paid coordinate evaluations")
        print("arbitrary-column primitives at 0/e, exact nonzero physical delayed residue at h",mu[-2][-1].str(12))
        print("literal lower rank two; old mu3 exactly in their span, full physical primitive rank exactly three")
        print("one exact invisible lower moment profile X J5, verified at all seven literal sites")
    return A,D13,q,old,mu,invisible,delay

if __name__=="__main__":front(True)
