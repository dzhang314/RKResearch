"""Original 15-stage dense-eight head and four separate strict final rows."""
from scalar import val,I,nodal,mul,add,scale,sol2,dot
from bound import read,ar,Z,O
from flint import arb,ctx
from pathlib import Path
from os import environ
from hashlib import sha256
import sys

P=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",P.parent))
BASE=R/"erk12-f13-true-jacobi-delayed-ten"
m=(BASE/"MANIFEST.sha256").read_bytes()
assert sha256(m).hexdigest()=="c71628961103785fbd1bc281edb4a7903f47f3f04eabe6b34ec6a827a1ebb5bd"
for line in m.decode().splitlines():
    h,n=line.split()
    assert sha256((BASE/n).read_bytes()).hexdigest()==h
original_bound=sys.modules.pop("bound")
sys.path.insert(0,str(BASE))
try:
    from physical import read_open,rank,extend,update,pad
finally:
    sys.path.pop(0)
    sys.modules["bound"]=original_bound
ctx.prec=1500

OLDIDX=(0,7,8,9,10,11,12,13,14)
def nz(v):
    assert 0 not in v,v
    return v
def zr(v):
    v=arb(v)
    assert 0 in v and v.rad()<ar("1e-90"),v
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
    rho,s,x,y,a=X
    rr=U["rr"];h,e0,z,w=[U[k]for k in ("h","e","z","w")]
    tt=rr+[h,e0,z,w];old=[Z]+tt
    U["low_norm"]=[O,s,x,y]
    U["sourceLo"]=U["pSrc"];U["polyLo"]=U["pLo"];U["kt"]=U["ky"];U["K"]=U["K5"]
    K3=nodal([Z,O,s])
    T=mul([O,-O],[-a,O])
    B=[I(mul(T,p),O,O)for p in U["pHi"]]
    E,Zc=[card(old,i)for i in (6,7)]
    MZ=I(mul(T,Zc),O,O);ME=I(mul(T,E),O,O)
    eta=ar("1/100000")
    zeta=(B[1]-h*B[0])/nz((e0-h)*MZ)
    xi=(B[0]-zeta*MZ-eta*ME)/MZ
    U["ht"]=[eta/nz(val(U["K"],h)),xi/nz(val(U["K"],h)),zeta/nz(val(U["K"],e0))]
    U["polyHi"]=[add(add(p,scale(E,-eta*h**i)),scale(Zc,-(xi*h**i+zeta*e0**i)))
                 for i,p in enumerate(U["pHi"])]
    for p in U["polyHi"][:3]:zr(I(mul(T,p),O,O))
    a0=(2*s/27-ar("32/405"))/nz((s-2)/27)
    P0=nodal([Z,Z,O,O,s,a0])
    P0=[(j+1)*u for j,u in enumerate(P0[1:])]
    P0=[u/nz(val(P0,s))for u in P0]
    A,D8=read_open()
    A.append(integ(D8,s))
    q0=[-v for v in e(D8,s)]+[O]
    D9=update(extend(D8,9)+[[Z]*9],P0,q0)
    Pin,Pvis=[mul(K3,f)for f in U["sourceLo"]]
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
    for F in LP[:2]:
        for j in range(1,5):
            v=moment(F,j)
            if j==3:v-=U["eps12"]*F[8]
            if j==4:v+=(F[8]-F[7])*U["eps12"]-F[8]*U["eps13"]
            zr(v-U["a"]**j*moment(F,0))
    for F in U["polyHi"][:3]:zr(moment(F,1)-U["a"]*moment(F,0))
    assert [len(r) for r in A]==list(range(15))
    assert all(any(0 not in u-v for u,v in zip(A[i],pad(A[j],i),strict=True))
               for i in range(15)for j in range(i))
    if emit:
        print("all 15 actual strict distinct rows, nine literal decoder evaluations")
        print("both original source columns and actual shared y tap; independent visible degree-eight lower direction")
        print("all physical old high interpolants from the actual coordinate products; truth at w with prior z tap",nz(C[3][2]).str(12))
    return A,D,allq,old,mu,U,LP

def build(emit=False):
    A,D,q,old,mu,U,LP=front(emit)
    a,b,w=[U[k]for k in ("a","b","w")]
    raw=[a,b,w,O];off=[a,b,O]
    zr(old[5]-b)
    nodes=old+[a,O]
    ws=[I(card(nodes,i),O,O)for i in range(11)]
    wb,W=ws[:9],ws[9:]
    split=ar("1/7")
    split_b=ar("1/11")
    wb[5]-=split_b
    wb[-1]-=split
    lam=[W[0],split_b,split,W[1]]
    for j in range(12):
        zr(dot(wb,[v**j for v in old])+dot(lam,[u**j for u in raw])-O/(j+1))
    for ell in lam:nz(ell)
    OC=[card(off,i)for i in range(3)]
    Vs=[];Us=[]
    for i,F in enumerate(LP):
        v=[I(mul(F,P),O,O)/ll for P,ll in zip(OC,lam[:2]+lam[-1:],strict=True)]
        v=v[:2]+[Z,v[-1]]
        u=[p-val(F,c)for p,c in zip(v,raw,strict=True)]
        zr(u[2])
        if i<2:zr(v[1])
        Vs.append(v);Us.append(u)
    T=[O-s for s in raw]
    M=[[Z]*4 for j in range(4)]
    M[1][0]=T[0]*T[0]/(2*nz(T[1]))
    M[2][1]=T[1]*T[1]/(2*nz(T[2]))
    for i in range(3):M[3][i]=T[i]-sum(M[j][i]for j in range(3))
    B=[[v*lam[i]/lam[j]for i,v in enumerate(r)]for j,r in enumerate(M)]
    for j,c in enumerate(raw):
        R=[f-sum(B[j][i]*val(p,raw[i])for i in range(j))+
           sum(Us[k][j]*q[k][l]for k in range(6))
           for l,(f,p) in enumerate(zip(integ(D,c),zip(*D,strict=True),strict=True))]
        A.append(R+B[j][:j]);zr(sum(A[-1])-c)
    weights=[Z]*15
    for j,v in zip(OLDIDX,wb,strict=True):weights[j]=v
    weights+=lam
    assert [len(r)for r in A]==list(range(19))
    assert all(any(0 not in u-v for u,v in zip(A[i],pad(A[j],i),strict=True))
               for i in range(19)for j in range(i))
    if emit:
        print("literal ingress only: actual 19 strict distinct rows, b/h receives a, w transmits raw b",nz(B[1][0]).str(16),nz(B[2][1]).str(16))
        print("ordinary scalar degree 11 earned on 11 distinct sites via the additional true nodal integral")
        print("all actual raw ordinary masses live",*[q.str(15)for q in lam])
    return A,weights,(D,q,old,mu,U,LP,raw,lam,Vs,Us,B)
if __name__=="__main__":build(True)
