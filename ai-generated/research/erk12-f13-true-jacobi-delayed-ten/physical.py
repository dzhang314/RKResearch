"""Literal signed physical head, raw mesh and non-pure second adjoint."""
from pathlib import Path
from os import environ
from hashlib import sha256
from itertools import combinations
from math import prod
from flint import arb,arb_mat
from bound import read,ar,Z,O,posguard
from formula import mul,nodal,val,I,det,dot,quot,J5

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

def bez(q,n,k):
    """Integral of K(Y)*(Q(X)N(Y)-N(X)Q(Y))/(Y-X)."""
    out=[Z]*(max(len(q),len(n))-1)
    mom=[I([Z]*i+k,O)for i in range(max(len(q),len(n)))]
    for i,a in enumerate(q):
        for j,b in enumerate(n):
            for u in range(abs(i-j)):
                out[min(i,j)+u]+=(a*b if j>i else -a*b)*mom[max(i,j)-u-1]
    return out

def card(nodes,i):
    p=nodal(nodes[:i]+nodes[i+1:])
    d=nz(val(p,nodes[i]))
    return [v/d for v in p]
def nprime(nodes,i):
    return nz(prod((nodes[i]-c for j,c in enumerate(nodes)if j!=i),start=O))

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
    jc=J5(O)
    az=[]
    for alpha in range(2):
        ss=old[1:5]
        f=[-v[alpha]/nz(c*val(jc,c))for v,c in zip(mu[1:5],ss,strict=True)]
        slope=(f[1]-f[0])/nz(ss[1]-ss[0])
        az.append([f[0]-ss[0]*slope,slope])
        for y0,v in zip(ss,f,strict=True):zero(val(az[-1],y0)-v)
    assert nzero(det(*az)) and nzero(mu[5][3])
    if emit:
        print("literal thirteen distinct strict rows; seven coordinate evaluations; degree-six decoder")
        print("two arbitrary-column truthful primitive sites: 0, e; h sees only delayed fourth mode")
        print("four literal low primitive pairs obey two independent affine Jacobi profiles")
    return A,D13,q,old,mu,az

RAW=("1/20","1/5","29/100","81/100","23/25","1")
def raw_frame(emit=False,mesh=RAW,pre=False):
    A,D,q,old,mu,az=front(emit)
    raw=list(map(ar,mesh))
    nodes=old+raw
    posguard([a-b for a,b in combinations(nodes,2)])
    b=[card(nodes,i)for i in range(13)]
    w=[Z,O,-O];jc=J5(O)
    assert 0<I(mul(w,mul(jc,jc)),O)
    xi=I(mul(w,mul(jc,jc)),O)
    wgt=[I(p,O)+xi*p[-1]for p in b]
    bw,lam=wgt[:7],wgt[7:]
    posguard(wgt)
    for k in range(12):zero(dot(wgt,[c**k for c in nodes])-O/(k+1))
    K,L,N=nodal(old),nodal(old[1:5]),nodal(raw)
    W,ra=quot(jc,old[-2]);W,rb=quot(W,old[-1])
    zero(ra);zero(rb)
    Ns=[nprime(raw,i)for i in range(6)]
    oc=[card(old,i)for i in range(7)]
    T=[O-v for v in raw]
    d=[(c-O)/nz(val(K,c)*r)for c,r in zip(raw,Ns,strict=True)]
    alpha=-lam[-2]*T[-2]**2/(2*nz(d[-2]))
    d=[alpha*v for v in d]
    assert nzero(alpha)
    def pm(m,a):return sum(m0[a]*h*c**m for m0,h,c in zip(mu,bw,old,strict=True))
    def marked(u,a,m):
        return [c**m*v+sum(s**m*mm[a]*val(p,c)for s,mm,p in zip(old,mu,oc,strict=True))
                for c,v in zip(raw,u,strict=True)]
    U=[]
    for a,f in enumerate(az):
        Q=mul(mul(W,f),[-O,O])
        for p in oc[1:5]:zero(I(mul(p,Q),O))
        F=[u+xi*v for u,v in zip(bez(Q,N,K),Q,strict=True)]
        zero(F[-1])
        P,rm=quot(F[:-1],O)
        zero(rm)
        for s,v,b0 in zip(old[1:5],mu[1:5],bw[1:5],strict=True):
            zero(val(P,s)+b0*v[a]*val([j*z for j,z in enumerate(L)if j],s)*val(N,s))
        U.append([val(P,c)/nz(w0*val(L,c)*r)for c,w0,r in zip(raw,lam,Ns,strict=True)])
        for m in range(6):zero(dot(lam,[c**m*t for c,t in zip(raw,U[-1],strict=True)])-pm(m,a))
        for m in range(4):zero(dot(d,marked(U[-1],a,m)))
    nraw=[card(raw,i)for i in range(6)]
    bar=[O/nz(w0*r)for w0,r in zip(lam,Ns,strict=True)]
    piv=nz(dot(d,bar))
    for a in (2,3):
        v=[sum(p[j]*pm(j,a)for j in range(6))/w0 for p,w0 in zip(nraw,lam,strict=True)]
        t=-dot(d,marked(v,a,0))/piv
        U.append([u+t*b for u,b in zip(v,bar,strict=True)])
        for m in range(5):zero(dot(lam,[c**m*t for c,t in zip(raw,U[-1],strict=True)])-pm(m,a))
        zero(dot(d,marked(U[-1],a,0)))
    for m in range(4):zero(dot(d,[c**m*val(K,c)for c in raw]))
    if emit:
        print("literal distinct raw mesh and nonzero signed scalar masses",*[1 if t>0 else -1 for t in lam])
        print("12 exact scalar marks and non-pure second deviation, both low 6 pure +4 paired, both delayed 5 pure +1 paired")
        print("all thirteen distinct scalar masses live, lower bound",min(abs(t).lower()for t in wgt).str(8))
        print("nonzero common second-deviation amplitude",alpha.str(17),"and delayed pair pivot",piv.str(12))
    if pre:return A,D,q,old,mu,az,raw,bw,lam,d,U,marked,xi
    om=[v/nz(w0)for v,w0 in zip(d,lam,strict=True)]
    M=[[Z for i in range(6)]for j in range(6)]
    used=[]
    def interp(j,t):
        return sum(v[j]*prod(((t-y[0])/nz(v[0]-y[0])for i,y in enumerate(used)if k!=i),start=O)
                   for k,v in enumerate(used))
    coef0=None
    for i in range(4,-1,-1):
        target=T[i]**2/2+om[i]
        if 1<=i<4:
            M[4][i]=target/nz(T[4])
        elif i==0:
            fit=[target,T[i]**3/3+om[i]*interp(1,T[i]),om[i]*interp(2,T[i])]
            for Js in combinations(range(1,5),3):
                mat=arb_mat([[v[j]for j in Js]for v in (T,[t*t for t in T],om)])
                if 0 not in mat.det():
                    coef0=mat.det()
                    out=mat.solve(arb_mat([[v]for v in fit]))
                    for k,j in enumerate(Js):M[j][i]=out[k,0]
                    break
            else:
                raise AssertionError("no chronological recipient triple")
        M[5][i]=T[i]-sum(M[j][i]for j in range(5))
        r1=sum(T[j]*M[j][i]for j in range(6))
        r2=sum(T[j]**2*M[j][i]for j in range(6))
        rd=sum(om[j]*M[j][i]for j in range(6))
        zero(r1-target)
        if i>=1:
            used.append((T[i],(r2-T[i]**3/3)/nz(om[i]),rd/nz(om[i])))
    assert coef0 is not None
    B=[[u*lam[i]/lam[j]for i,u in enumerate(v)]for j,v in enumerate(M)]
    for i in range(6):
        zero(sum(M[j][i]for j in range(6))-T[i])
        zero(sum(T[j]*M[j][i]for j in range(6))-T[i]**2/2-om[i])
        zero(sum(T[j]**2*M[j][i]for j in range(6))-T[i]**3/3-om[i]*interp(1,T[i]))
        zero(sum(om[j]*M[j][i]for j in range(6))-om[i]*interp(2,T[i]))
    if emit:print("strict late transport with actual chronological 3x3 donor determinant",coef0.str(10))
    return A,D,q,old,mu,az,raw,bw,lam,d,U,B,marked

def build(emit=False,mesh=RAW):
    A,D,q,old,mu,az,raw,bw,lam,d,U,B,mark=raw_frame(emit,mesh)
    for i,c in enumerate(raw):
        row=[a-sum(B[i][j]*val(v,raw[j])for j in range(i))
            +sum(U[k][i]*q[k][l]for k in range(4))
            for l,(a,v) in enumerate(zip(integ(D,c),zip(*D,strict=True),strict=True))]
        A.append(row+B[i][:i])
        zero(sum(A[-1])-c)
    b=[Z]*13
    for i,w in zip(OLDIDX,bw,strict=True):b[i]=w
    b+=lam
    assert [len(r)for r in A]==list(range(19))
    assert all(any(0 not in u-v for u,v in zip(A[i],pad(A[j],i),strict=True))
               for i in range(19)for j in range(i))
    return A,b,(D,q,old,mu,raw,d,lam,U,B,mark)
if __name__=="__main__":build(True)
