"""Original nineteen strict physical rows for the off-old two-live-feed chart."""
import json
from pathlib import Path
from os import environ
from itertools import combinations
from hashlib import sha256
from flint import arb
from arm import val,I,mul,nodal,add,scale,sol2,dot,det2,prim,solve
from bound import read,ar,Z,O

def pad(a,n):
    assert len(a)<=n
    return list(a)+[Z]*(n-len(a))
def extend(A,n):return [pad(x,n)for x in A]
def update(A,p,q):return [[u+v*r for u,v in zip(row,q,strict=True)]for row,r in zip(A,p,strict=True)]

def opening(theta):
    P=Path(environ.get("RK_RESEARCH_DIR",Path(__file__).resolve().parent.parent))
    raw=(P/"erk11-fourteen-joint-positive-shifts"/"opening.json").read_bytes()
    assert sha256(raw).hexdigest()=="cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8"
    q=json.loads(raw)
    def a(x):
        p,v=[val(list(map(ar,p0)),theta)for p0 in x]
        return p/nz(v)
    assert all(0 not in a(v)for v in q["pivots"])
    A=[[a(x)/theta for x in r]for r in q["A"]]
    D=[[theta**j*a(x)for x in r]for j,r in enumerate(q["Pi"])]
    return A,D

OLDIDX=(0,7,8,9,10,11,12,13,14)
def nz(v):
    assert 0 not in v,v
    return v
def zr(v):
    v=arb(v)
    assert 0 in v and v.rad()<ar("1e-55"),v
def e(D,c):return [val(a,c)for a in zip(*D,strict=True)]
def integ(D,c):return [I(a,c,O)for a in zip(*D,strict=True)]
def card(c,i):
    f=nodal(c[:i]+c[i+1:])
    q=nz(val(f,c[i]))
    return [v/q for v in f]
def combine(R,C):
    return [sum(v*p[j]for v,p in zip(R,C,strict=True))for j in range(len(C[0]))]
def moment(p,j):
    return I([0]*j+mul([O,-O],p),O,O)

def front(emit=False):
    X,U=read()
    rho,u,x0,y0,a,b,h,e0,z,w,theta=X
    s,x,y=u/rho,x0/rho,y0/rho
    rr=[rho,u,x0,y0];old=U["old"]
    U["low_norm"]=[O,s,x,y]
    U["polyLo"]=U["Plo"];U["kt"]=U["ky"];U["K"]=U["K5"]
    ce,cz,cw=[card(old,i)for i in (6,7,8)]
    P=[prim([Z]*i+U["K5"],O)for i in range(4)]
    P[3]=add(P[3],scale(U["K9"],-O/9))[:-1]
    E=[I(mul(U["Epoly"],p0),O,O)for p0 in P[:3]]
    R=[I(mul(U["Rpoly"],p0),O,O)for p0 in P[:3]]
    fs=[[O,O,O],[h,e0,z],[h*h,e0*e0,z*z]]
    AA,da=solve(fs,E);BB,_=solve(fs,R);nz(da)
    Uc=[I(mul(U["Epoly"],p0),O,O)for p0 in (cz,cw)]
    Ut=[I(mul(U["Rpoly"],p0),O,O)for p0 in (cz,cw)]
    kz=AA[2]/nz(Uc[1]);zr(BB[2]-kz*Ut[1])
    (wh,kh),d0=sol2([Uc[0],Ut[0]],[Uc[1],Ut[1]],[AA[0],BB[0]])
    (we,ke),_=sol2([Uc[0],Ut[0]],[Uc[1],Ut[1]],[AA[1],BB[1]])
    nz(d0)
    hv,ev,zv=[nz(val(U["K"],r))for r in (h,e0,z)]
    U["ht"]=[wh/hv,we/ev,kh/hv,ke/ev,kz/zv]
    U["polyHi"]=[add(add(p0,scale(cz,-wh*h**i-we*e0**i)),
                    scale(cw,-kh*h**i-ke*e0**i-kz*z**i))for i,p0 in enumerate(P)]
    # Derive the original free-sigma F9 rank-one correction at movable theta.
    aa=(12*theta*theta-45*theta+40)/(15*nz(theta-2)**2)
    bb=2/nz(theta);v=theta*aa;omega=v**3*(3*v*v-15*v+20)/16
    Q0=nodal([Z,Z,O,O])
    L=[]
    for j in range(3):
        p=[(i+1)*u for i,u in enumerate(([Z]*j+Q0)[1:])]
        L.append(val(p,aa)-omega*val(p,bb))
    a0=(s*L[1]-L[2])/nz(s*L[0]-L[1])
    P0=nodal([Z,Z,O,O,s,a0])
    P0=[(j+1)*u for j,u in enumerate(P0[1:])]
    P0=[u/nz(val(P0,s))for u in P0]
    zr(val(P0,aa)-omega*val(P0,bb))
    for c0 in (O,s):zr(I(P0,c0,O))
    A,D8=opening(theta)
    A.append(integ(D8,s))
    q0=[-v for v in e(D8,s)]+[O]
    D9=update(extend(D8,9)+[[Z]*9],P0,q0)
    Pin,Pvis=U["src"]
    g=[val(Pin,c)for c in (x,y)]
    t=[val(Pvis,c)for c in (x,y)]
    # Columns g,t are the two physical qx/qy evaluations.
    w0,d=sol2(g,t,[O,Z]);w1,_=sol2(g,t,[Z,O])
    nz(d)
    Hx=add(scale(Pin,w0[0]),scale(Pvis,w0[1]))
    Hy=add(scale(Pin,w1[0]),scale(Pvis,w1[1]))
    assert nz(val(Hx,x)).lower()>ar(".99")
    for f,q in zip((Hx,Hy),((O,Z),(Z,O)),strict=True):
        for c,v in zip((x,y),q,strict=True):zr(val(f,c)-v)
    qx=[-u for u in e(D9,x)]+[O,Z]
    qy=[-u for u in e(D9,y)]+[Z,O]
    A.append(integ(D9,x))
    A.append([a+U["kt"]*b/rho for a,b in zip(integ(D9,y)+[Z],qx[:-1],strict=True)])
    D11=update(update(extend(D9,11),Hx,qx),Hy,qy)
    D11=[[r/rho**i for r in row]for i,row in enumerate(D11)]
    A=[[rho*r for r in row]for row in A]
    Cs=[card(old,i)for i in range(5,9)]
    Q=[[-v for v in e(D11,c)]+[O if i==j else Z for j in range(4)]
       for i,c in enumerate((h,e0,z,w))]
    D=extend(D11,15)+[[Z]*15 for _ in range(3)]
    C=[[I(f,c,O)for f in Cs]for c in (h,e0,z,w)]
    wh,we,kh,ke,kz=U["ht"]
    taps=[[],[],[wh,we],[kh,ke,kz]]
    mu=[[Z]*6]+[[rho*I(Hx,t0,O)-(j==3)*U["kt"],rho*I(Hy,t0,O)]+[I(f,c,O)for f in Cs]
                for j,(t0,c) in enumerate(zip(U["low_norm"],rr,strict=True))]
    for i,c in enumerate((h,e0,z,w)):
        R=integ(D11,c)+[Z]*i
        for j,v in enumerate(taps[i]):
            R=[a+v*b for a,b in zip(R,Q[j][:11+i],strict=True)]
        (lo,_)=sol2([g[0],t[0]],[g[1],t[1]],[val(f,c)for f in U["polyLo"]])
        R=[v-lo[0]*u-lo[1]*r for v,u,r in zip(R,pad(qx,len(R)),pad(qy,len(R)),strict=True)]
        A.append(R)
        D=update(D,Cs[i],Q[i])
        mu.append(lo+[v-(taps[i][j]if j<len(taps[i]) else Z)for j,v in enumerate(C[i])])
    allq=[pad(qx,15),pad(qy,15)]+Q
    for ii,c,mu0 in zip(OLDIDX,old,mu,strict=True):
        zr(sum(A[ii])-c)
        for j,v in enumerate(e(D,c)):zr(v-int(ii==j))
        for j,(f,a) in enumerate(zip(integ(D,c),pad(A[ii],15),strict=True)):
            zr(f-a-dot(mu0,[q0[j]for q0 in allq]))
        for j,F in enumerate(U["polyLo"]):
            zr(dot(mu0[:2],[g[0],g[1]] if j==0 else [t[0],t[1]])-val(F,c))
        for i,F in enumerate(U["polyHi"]):
            data=[val(U["K"],u)*u**i for u in (h,e0,z,w)]
            zr(dot(mu0[2:],data)-val(F,c))
    CN=[card(old,i)for i in range(9)]
    LP=[combine([v[i]for v in mu],CN)for i in range(6)]
    assert any(0 not in F[8]for F in LP[:2])
    i0=next(i for i,F in enumerate(LP[:2])if 0 not in val(F,w))
    assert 0 not in val(U["Plo"][0],w)
    nz(mu[-1][i0])
    assert [len(r) for r in A]==list(range(15))
    assert all(any(0 not in u-v for u,v in zip(A[i],pad(A[j],i),strict=True))
               for i in range(15)for j in range(i))
    if emit:
        print("all 15 actual strict distinct rows, nine literal decoder evaluations")
        print("actual x/y pivot, shared y tap and physical lower degree-eight direction")
        print("genuine rough old w primitive: actual low coefficient",mu[-1][i0].str(18))
    return A,D,allq,old,mu,U,LP

def build(emit=False):
    A,D,q,old,mu,U,LP=front(emit)
    raw=U["raw"];a,b,w,_=raw
    lam=U["lam"];R=[card(raw,i)for i in range(4)]
    assert all(0 not in v for v in lam)
    V=[[I(mul(P,C),O,O)/v for C,v in zip(R,lam,strict=True)]for P in LP]
    W=[[v-val(P,c)for c,v in zip(raw,row,strict=True)]for P,row in zip(LP,V,strict=True)]
    nodes=old+[a,b,O]
    wt=[I(card(nodes,j),O,O)for j in range(12)]
    wb=wt[:9]
    wb[-1]-=lam[2]
    for i,j in enumerate((0,1,3)):zr(wt[9+i]-lam[j])
    for j in range(14):
        shift=U["eps"][j-12] if j>=12 else Z
        zr(dot(wb,[v**j for v in old])+dot(lam,[v**j for v in raw])-O/(j+1)-shift)
    for i,P in enumerate(U["Plo"]):
        F=[I(mul(P,C),O,O)/v for C,v in zip(R,lam,strict=True)]
        for k in range(3):
            zr(F[k]-(U["v"][k]if i else Z))
        for j in range(6):
            shift=(U["eps"][0]*P[12-j]if j>=4 and len(P)>12-j else Z)
            shift+=(U["eps"][1]*P[13-j]if j>=5 and len(P)>13-j else Z)
            zr(dot(lam,[x**j*f for x,f in zip(raw,F,strict=True)])-I([Z]*j+P,O,O)-shift)
    T=[O-v for v in raw]
    M=[[Z]*4 for _ in range(4)]
    M[1][0],M[2][0],M[2][1]=U["M"]
    for i in range(3):M[3][i]=T[i]-sum(r[i]for r in M[:3])
    N=[[v*lam[i]/l for i,v in enumerate(row)]for row,l in zip(M,lam,strict=True)]
    dd=[]
    for j in range(3):
        dd.append([sum(lam[k]*T[k]**j*N[k][i]for k in range(4))-lam[i]*T[i]**(j+1)/(j+1)
                   for i in range(4)])
    for x in dd[0]:zr(x)
    e0=dd[1][:3];d2=dd[2][:3]
    for a0,b0 in zip(e0,U["eta"],strict=True):zr(a0-b0);nz(a0)
    for a0,b0 in zip(d2,U["rho"],strict=True):zr(a0-b0);nz(a0)
    b0=U["beta"];alpha=2*(O-w)/3-b0*w
    for i,c in enumerate(raw[:3]):zr(d2[i]-(alpha+b0*c)*e0[i])
    k0=[val(U["K9"],c)for c in raw[:3]]
    zr(dot(e0,k0));nz(dot(d2,k0))
    for a0,c,v0 in zip(k0,raw[:3],U["v"],strict=True):
        nz(v0);zr(a0-(c-w)*v0)
    zr(dot(e0,U["v"]));zr(dot(d2,U["v"]))
    zr(dot(e0,[dot(row[:3],U["v"])for row in N[:3]]))
    mt=[]
    for L in U["polyHi"]:
        vs=[I(mul(L,R[i]),O,O)/lam[i]for i in range(3)]
        mt.append(dot(e0,vs))
    for x in mt:zr(x)
    for P in U["polyHi"][:3]:zr(I(mul(P,U["Rpoly"]),O,O))
    P3=U["polyHi"][3]
    S=I(mul(P3,U["Rpoly"]),O,O)
    Q0=dot(U["rho"],[val(U["K9"],c)for c in raw[:3]])
    Nv=[dot(row[:3],U["v"])for row in N[:3]]
    zr(S+Q0/9-dot(U["rho"],Nv)-U["secondhigh"])
    for i,c in enumerate(raw):
        row=[v-sum(N[i][j]*val(p,raw[j])for j in range(i))+
             sum(WW[i]*QQ[l]for WW,QQ in zip(W,q,strict=True))
             for l,(v,p) in enumerate(zip(integ(D,c),zip(*D,strict=True),strict=True))]
        A.append(row+N[i][:i]);zr(sum(A[-1])-c)
    bs=[Z]*15
    for j,v in zip(OLDIDX,wb,strict=True):bs[j]=v
    bs+=lam
    assert all(0 not in u for u in wb)
    assert [len(r)for r in A]==list(range(19))
    assert all(any(0 not in u-v for u,v in zip(A[i],pad(A[j],i),strict=True))
               for i in range(19)for j in range(i))
    if emit:
        print("nineteen literal strict distinct rows; actual all-three-live eta and independent rho")
        print("original weighted low and first high identities paid; exact no-feedback eta Nv")
    return A,bs,(D,q,old,mu,U,LP,raw,lam,V,W,N,dd)

if __name__=="__main__":build(True)
