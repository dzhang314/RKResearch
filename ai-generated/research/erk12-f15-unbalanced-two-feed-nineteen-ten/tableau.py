"""Original nineteen strict physical rows for the off-old two-live-feed chart."""
import json
from pathlib import Path
from os import environ
from itertools import combinations
from hashlib import sha256
from flint import arb
from moving import val,I,mul,nodal,add,scale,sol2,dot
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
    rho,s,x,y,a,theta,beta,tau=X
    rr=U["rr"];h,e0,z,w=[U[k]for k in ("h","e","z","w")]
    tt=rr+[h,e0,z,w];old=[Z]+tt
    U["low_norm"]=[O,s,x,y]
    U["polyLo"]=U["pLo"];U["kt"]=U["ky"];U["K"]=U["K5"]
    eta,chi,zeta=U["htaps"]
    U["ht"]=[eta/nz(val(U["K"],h)),chi/nz(val(U["K"],h)),zeta/nz(val(U["K"],e0))]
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
    zr(C[3][3])
    k1,k2,k3=U["ht"]
    taps=[[],[k1],[k2,k3],C[3][:3]]
    mu=[[Z]*6]+[[rho*I(Hx,t0,O)-(j==3)*U["kt"],rho*I(Hy,t0,O)]+[I(f,c,O)for f in Cs]
                for j,(t0,c) in enumerate(zip(U["low_norm"],rr,strict=True))]
    for i,c in enumerate((h,e0,z,w)):
        R=integ(D11,c)+[Z]*i
        for j,v in enumerate(taps[i]):
            R=[a+v*b for a,b in zip(R,Q[j][:11+i],strict=True)]
        (lo,_)=sol2([g[0],t[0]],[g[1],t[1]],[val(f,c)for f in U["polyLo"]])
        if i==3:
            for v in lo:zr(v)
            lo=[Z,Z]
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
    for i,F in enumerate(U["polyHi"]):
        if i<3:
            for C0 in (U["BF"],U["CF"]):zr(I(mul(F,C0),O,O))
        else:zr(I(mul(F,U["BF"]),O,O)-U["amp"])
    nz(C[3][2])
    assert [len(r) for r in A]==list(range(15))
    assert all(any(0 not in u-v for u,v in zip(A[i],pad(A[j],i),strict=True))
               for i in range(15)for j in range(i))
    if emit:
        print("all 15 actual strict distinct rows, nine literal decoder evaluations")
        print("actual x/y pivot, shared y tap and physical lower degree-eight direction")
        print("all physical old high interpolants from the actual coordinate products; truth at w with prior z tap",nz(C[3][2]).str(12))
    return A,D,allq,old,mu,U,LP
def build(emit=False):
    A,D,q,old,mu,U,LP=front(emit)
    a,b,w=[U[k]for k in ("a","b","w")]
    raw=[a,b,w,O];off=[a,b,O]
    lam=U["lam"]
    assert all(0<l for l in lam)
    cn=[card(old,i)for i in range(9)]
    wb=[I(p,O,O)-dot(lam,[val(p,c)for c in raw])for p in cn]
    for j in range(14):
        adj=U["eps12"] if j==12 else U["eps13"] if j==13 else Z
        zr(dot(wb,[v**j for v in old])+dot(lam,[u**j for u in raw])-O/(j+1)-adj)
    nodes=old+off
    ww=[I(card(nodes,i),O,O)for i in range(12)]
    for i,v in enumerate(wb):zr(v-ww[i]+(lam[2]if i==8 else Z))
    for i,j in enumerate((0,1,3)):zr(ww[9+i]-lam[j])
    OC=[card(off,i)for i in range(3)]
    Vs=[];Us=[]
    for F in LP:
        v=[I(mul(F,P),O,O)/ll for P,ll in zip(OC,lam[:2]+lam[-1:],strict=True)]
        v=v[:2]+[Z,v[-1]]
        u=[p-val(F,c)for p,c in zip(v,raw,strict=True)]
        zr(u[2])
        Vs.append(v);Us.append(u)
    for p,v0,v1 in zip(U["pLo"],(Z,U["VA"]),(Z,U["VB"]),strict=True):
        zr(I(mul(p,OC[0]),O,O)/lam[0]-v0)
        zr(I(mul(p,OC[1]),O,O)/lam[1]-v1)
    assert 0 not in U["VA"] and 0 not in U["VB"]
    for i,P in enumerate(LP[:2]):
        for j in range(6):
            m=I([Z]*j+P,O,O)
            if j>=4:m+=U["eps12"]*P[12-j]
            if j==5:m+=U["eps13"]*P[8]
            zr(dot(lam,[x**j*u for x,u in zip(raw,Vs[i],strict=True)])-m)
    T=[O-s for s in raw]
    M=[[Z]*4 for j in range(4)]
    B0=U["B"];A0=U["A"];S=U["S"];tau=3*B0-2*A0
    M[1][0]=A0*A0*(A0-B0)/(B0*B0)
    M[2][0]=A0*A0*tau/(2*S*B0);M[2][1]=B0*B0/(2*S)
    for i in range(3):M[3][i]=T[i]-sum(M[j][i]for j in range(3))
    B=[[v*lam[i]/lam[j]for i,v in enumerate(r)]for j,r in enumerate(M)]
    nus=B[2][:2]
    for p,q0 in zip((B[2][0],B[2][1],B[1][0]),U["raw_taps"],strict=True):zr(p-q0)
    K9=U["K9"]; kk=[nz(val(K9,c))for c in raw[:2]]
    KK=nz(dot(nus,kk))
    dz=[]
    for j in range(4):
        d=[sum(lam[k]*T[k]**j*B[k][i]for k in range(4))-lam[i]*T[i]**(j+1)/(j+1)
           for i in range(4)]
        dz.append(d)
    for v in dz[0]+dz[1][:2]+dz[1][3:]:zr(v)
    for i in range(2):
        zr(dz[2][i]-lam[2]*(S*S-2*S*B0/3)*B[2][i])
    for L,V in zip(LP[:2],Vs[:2],strict=True):
        zr(dot(nus,V[:2]))
        zr(dot(nus,[x*v for x,v in zip(raw[:2],V[:2],strict=True)])-KK*L[8])
        zr(L[7]-(a+b+K9[8]-dot(nus,[x*v for x,v in zip(raw[:2],kk,strict=True)])/KK)*L[8])
    for j,c in enumerate(raw):
        R=[f-sum(B[j][i]*val(p,raw[i])for i in range(j))+
           sum(Us[k][j]*q[k][l]for k in range(6))
           for l,(f,p) in enumerate(zip(integ(D,c),zip(*D,strict=True),strict=True))]
        A.append(R+B[j][:j]);zr(sum(A[-1])-c)
    weights=[Z]*15
    for j,v in zip(OLDIDX,wb,strict=True):weights[j]=v
    weights+=lam
    assert all(0 not in u for u in wb)
    assert [len(r)for r in A]==list(range(19))
    assert all(any(0 not in u-v for u,v in zip(A[i],pad(A[j],i),strict=True))
               for i in range(19)for j in range(i))
    if emit:
        print("actual 19 strict distinct rows; original w honest and distinct from actual raw w")
        print("13 live assigned weights, all four raw positive; true scalar offsets",
              U["eps12"].str(17),U["eps13"].str(17))
        print("unbalanced true signed raw K9 feed",KK.str(17),"; both original marked low checks")
    return A,weights,(D,q,old,mu,U,LP,raw,lam,Vs,Us,B,dz)

if __name__=="__main__":build(True)
