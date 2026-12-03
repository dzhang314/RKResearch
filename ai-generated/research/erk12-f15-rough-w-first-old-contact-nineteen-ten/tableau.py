"""Original nineteen strict physical rows for the off-old two-live-feed chart."""
import json
from pathlib import Path
from os import environ
from itertools import combinations
from hashlib import sha256
from flint import arb
from contact import val,I,mul,nodal,add,scale,sol2,dot,det2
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
    rho,u,x0,y0,b,h,e0,w,theta,LA,shift=X
    a=u;z=U["z"]
    s,x,y=u/rho,x0/rho,y0/rho
    rr=[rho,u,x0,y0];old=U["old"]
    U["low_norm"]=[O,s,x,y]
    U["polyLo"]=U["pLo"];U["kt"]=U["ky"];U["K"]=U["K5"]
    eta,chi,zeta,kh,ke,kz=U["htaps"]
    kh0,ke0,kz0=[nz(val(U["K"],j))for j in (h,e0,z)]
    U["ht"]=[eta/kh0,chi/kh0,zeta/ke0,kh/kh0,ke/ke0,kz/kz0]
    U["polyHi"]=U["LP"]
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
    Pin,Pvis=U["pSrc"]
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
    k1,k2,k3,k4,k5,k6=U["ht"]
    taps=[[],[k1],[k2,k3],[k4,k5,k6]]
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
        mu.append(lo+[v-(taps[i][j]if j<i else Z)for j,v in enumerate(C[i])])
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
    assert 0 not in U["Jw"]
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
    lam=U["lam"]
    assert all(0 not in v for v in lam)
    OC=[card(raw,i)for i in range(4)]
    V=[[I(mul(p,C),O,O)/l for C,l in zip(OC,lam,strict=True)]for p in LP]
    UU=[[u-val(p,c)for u,c in zip(v,raw,strict=True)]for p,v in zip(LP,V,strict=True)]
    nodes=old+[b,O]
    cc=[I(card(nodes,j),O,O)for j in range(11)]
    wb=cc[:9]
    wb[2]-=lam[0]
    wb[-1]-=lam[2]
    for i,j in enumerate((1,3)):zr(cc[i+9]-lam[j])
    assert all(0 not in v for v in wb)
    for j in range(14):
        delta=U["eps"][j-12]if j>=12 else Z
        zr(dot(wb,[c**j for c in old])+dot(lam,[c**j for c in raw])-O/(j+1)-delta)
    for j,F in enumerate(U["pLo"]):
        vs=[I(mul(F,C),O,O)/l for C,l in zip(OC,lam,strict=True)]
        zr(vs[2])
        for r in range(6):
            m=I([Z]*r+F,O,O)
            if r>=4 and len(F)>12-r:m+=U["eps"][0]*F[12-r]
            if r>=5 and len(F)>13-r:m+=U["eps"][1]*F[13-r]
            zr(dot(lam,[x**r*v for x,v in zip(raw,vs,strict=True)])-m)
        if j==0:
            for k in (0,1):zr(vs[k])
        else:
            for v,s in zip(vs[:2],U["visible"],strict=True):zr(v-s)
    wt=[O-x for x in raw]
    M=[[Z]*4 for _ in range(4)]
    M[2][0],M[2][1],M[1][0]=U["m"]
    for i in range(3):M[3][i]=wt[i]-sum(r[i]for r in M[:3])
    N=[[v*lam[i]/l for i,v in enumerate(row)]for row,l in zip(M,lam,strict=True)]
    RR=[]
    for j in range(3):
        d=[sum(lam[k]*wt[k]**j*N[k][i]for k in range(4))-lam[i]*wt[i]**(j+1)/(j+1)
           for i in range(4)]
        RR.append(d)
    for z in RR[0]+RR[1][:2]+RR[1][3:]:zr(z)
    for v,q0 in zip(RR[2][:2],U["d2"],strict=True):zr(v-q0)
    for v,q0 in zip(N[2][:2],U["n"],strict=True):zr(v-q0)
    assert 0 not in N[2][0] and 0 not in N[2][1]
    qdet=det2(RR[2][:2],N[2][:2])
    assert 0 not in qdet
    Z0,Z1=RR[2][:2]
    for P,v in zip(LP[:2],V[:2],strict=True):
        zr(v[2]);zr(Z0*v[0]+Z1*v[1])
        A0=dot([Z0,Z1],[val(U["K9"],u)for u in raw[:2]])
        zr(a*Z0*v[0]+b*Z1*v[1]-A0*P[8])
        zr(P[7]-U["k7"]*P[8])
    for i,P in enumerate(U["polyHi"]):
        C=I(mul(P,OC[2]),O,O)/lam[2]
        if i<2:zr(C)
        if i==2:zr(C)
        if i==3:
            C2=I(mul(U["polyHi"][2],OC[2]),O,O)/lam[2]
            zr(C+U["k0"]*C2-U["wamp"])
    # The raw w actuator U_w is genuinely allowed in this chart.
    assert any(0 not in U0[2]for U0 in UU)
    for j,c in enumerate(raw):
        row=[f-sum(N[j][i]*val(p,raw[i])for i in range(j))+
             sum(UU[k][j]*q[k][l]for k in range(6))
             for l,(f,p) in enumerate(zip(integ(D,c),zip(*D,strict=True),strict=True))]
        A.append(row+N[j][:j])
        zr(sum(A[-1])-c)
    weights=[Z]*15
    for j,v in zip(OLDIDX,wb,strict=True):weights[j]=v
    weights+=lam
    assert [len(r)for r in A]==list(range(19))
    assert all(any(0 not in u-v for u,v in zip(A[i],pad(A[j],i),strict=True))
               for i in range(19)for j in range(i))
    if emit:
        print("actual 19 strict distinct rows on 11 scalar labels, all 13 assigned weights live")
        print("all original low Vw, six pure marks and degree-eight paired identities; true independent paired determinant",qdet.str(18))
    return A,weights,(D,q,old,mu,U,LP,raw,lam,V,UU,N,RR)

if __name__=="__main__":build(True)
