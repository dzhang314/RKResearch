"""Literal 15+4 balanced live-feed low ingress, not a higher-order method."""
from core import read,ar,Z,O,val,I,mul,nodal,dot,read_open,rank,extend,update,pad,nz,zr,card,geom

OLDIDX=(0,7,8,9,10,11,12,13,14)

def e(D,c):return [val(p,c)for p in zip(*D,strict=True)]
def intD(D,c):return [I(p,c)for p in zip(*D,strict=True)]
def scale(p,q):return [q*u for u in p]
def det(x,y):return x[0]*y[1]-x[1]*y[0]
def combine(a,Q):return [sum(v*P[j]for v,P in zip(a,Q,strict=True))for j in range(len(Q[0]))]

def front(emit=False,h0="3/5",e0="3/20"):
    head=read()
    V,G=head
    s,rho,x,eh=V;y=G["y"]
    q=geom(head,ar(h0),ar(e0),G["h"])
    gap,nod,data=q
    h,e0,z,w,a,b,T0,T1,xi,K9,mm,dw,d,p0=data
    assert gap>ar(".055") and all(0<v<1 for v in nod[1:-1])
    old=nod[:9];raw=[a,b,w,O]
    A,D8=read_open()
    p=nodal([Z,Z,O,O,s,G["sig_release"]])
    p=[(i+1)*v for i,v in enumerate(p[1:])]
    p=[v/nz(val(p,s))for v in p]
    A.append(intD(D8,s))
    q0=[-v for v in e(D8,s)]+[O]
    D9=update(extend(D8,9)+[[Z]*9],p,q0)
    f,g=G["H"];vx,vy=G["ex"],G["ey"]
    den=nz(det(vx,vy))
    hx=[(vy[1]*v-vy[0]*w0)/den for v,w0 in zip(f,g,strict=True)]
    hy=[(-vx[1]*v+vx[0]*w0)/den for v,w0 in zip(f,g,strict=True)]
    qx=[-v for v in e(D9,x)]+[O,Z]
    qy=[-v for v in e(D9,y)]+[Z,O]
    A.extend([intD(D9,x),[a+G["tap"]*b for a,b in zip(intD(D9,y)+[Z],qx[:-1],strict=True)]])
    D11=update(update(extend(D9,11),hx,qx),hy,qy)
    D11=[[v/rho**j for v in row]for j,row in enumerate(D11)]
    A=[[rho*v for v in row]for row in A]

    J5=[-O/132,5*O/33,-10*O/11,25*O/11,-5*O/2,O]
    XJ=[Z]+J5
    Vlo=[[rho*I(hx,ss)-(j==3)*rho*G["tap"],rho*I(hy,ss)]
         for j,ss in enumerate([O,s,x,y])]
    t,u=old[1:3]
    EX=[]
    for i in range(2):
        g0=Vlo[0][i]/nz(val(XJ,t));g1=Vlo[1][i]/nz(val(XJ,u))
        r=(g1-g0)/nz(u-t)
        P=mul(XJ,[g0-r*t,r])
        EX.append(P)
        for j,c in enumerate(old[1:5]):zr(val(P,c)-Vlo[j][i])
    lo_det=nz(det(EX[0][6:8],EX[1][6:8]))
    Cs=[card(old,i)for i in range(5,9)]
    qq=[[-v for v in e(D11,c)]+[O if i==j else Z for j in range(4)]
         for i,c in enumerate((h,e0,z,w))]
    D=extend(D11,15)+[[Z]*15 for _ in range(3)]
    MC=[[I(p,c)for p in Cs]for c in (h,e0,z,w)]
    zr(MC[3][3])
    C0=[[Z]*6]+[[*v]+[I(P,c)for P in Cs]for v,c in zip(Vlo,old[1:5],strict=True)]
    for i,c in enumerate((h,e0,z,w)):
        R0=intD(D11,c)+[Z]*i
        v=[val(P,c)for P in EX]
        if i==3:
            nz(MC[3][2])
            for j in range(3):
                R0=[a+MC[3][j]*b for a,b in zip(R0,qq[j][:len(R0)],strict=True)]
            for l in v:zr(l)
            C0.append([Z]*6)
        else:
            R0=[r-v[0]*p-v[1]*q for r,p,q in zip(R0,pad(qx,len(R0)),pad(qy,len(R0)),strict=True)]
            C0.append([*v]+MC[i])
        A.append(R0)
        D=update(D,Cs[i],qq[i])
    Q=[pad(qx,15),pad(qy,15)]+qq
    for k,c,v in zip(OLDIDX,old,C0,strict=True):
        zr(sum(A[k])-c)
        for j,s0 in enumerate(e(D,c)):zr(s0-int(k==j))
        for j,(p,q) in enumerate(zip(intD(D,c),pad(A[k],15),strict=True)):
            zr(p-q-dot(v,[q0[j]for q0 in Q]))
    assert [len(r)for r in A]==list(range(15))
    assert all(any(0 not in a-b for a,b in zip(A[i],pad(A[j],i),strict=True))
               for i in range(15)for j in range(i))
    if emit:
        print('actual x/y, h/e/z/w cardinal, and two affine-Jacobi coefficient pivots nonzero;',
              'affine minor',lo_det.str(14))
    return A,D,Q,old,C0,nod,data,EX

def build(emit=False):
    A,D,q,old,mu,nod,data,EX=front(emit)
    h,e0,z,w,a,b,T0,T1,xi,K9,mm,dw,d,p0=data
    raw=[a,b,w,O];off=[a,b,O]
    weights=[I(card(nod,i),O)for i in range(12)]
    w0,lam=weights[:9],weights[9:]
    split=ar("1/7")
    w0[-1]-=split
    lam=lam[:2]+[split,lam[-1]]
    assert all(v>0 for v in lam)
    assert min(abs(v).lower()for v in w0+lam)>ar('.02')
    for i in range(13):
        zr(dot(w0,[c**i for c in old])+dot(lam,[c**i for c in raw])-1/ar(i+1)-(xi if i==12 else Z))
    zr(xi+I(mul(K9,nodal(off)),O))

    NC=[card(old,i)for i in range(9)]
    LP=[combine([v[i]for v in mu],NC)for i in range(6)]
    for i in range(2):
        for j,u in enumerate(EX[i]):zr(LP[i][j]-u)
        zr(LP[i][8])
    OC=[card(off,i)for i in range(3)]
    Vs=[];Us=[]
    for j,L in enumerate(LP):
        v=[I(mul(L,P),O)/q0 for P,q0 in zip(OC,lam[:2]+lam[-1:],strict=True)]
        v=v[:2]+[Z,v[2]]
        u=[x-val(L,c)for x,c in zip(v,raw,strict=True)]
        zr(u[2])
        if j<2:
            zr(v[0]);zr(v[1])
            for j0 in range(6):
                zr(dot(lam,[c**j0*v0 for c,v0 in zip(raw,v,strict=True)])-
                   I([Z]*j0+L,O)-(xi*L[7] if j0==5 else Z))
        Vs.append(v);Us.append(u)
    T=[O-u for u in raw]
    S=T[2]
    M=[[Z]*4 for _ in range(4)]
    M[2][0]=T0*T0*(3*T1-2*T0)/(2*nz(S)*nz(T1))
    M[2][1]=T1*T1/(2*S)
    M[1][0]=T0*T0*(T0-T1)/(T1*T1)
    for i in range(3):M[3][i]=T[i]-sum(M[j][i]for j in range(3))
    B=[[v*lam[i]/lam[j]for i,v in enumerate(r)]for j,r in enumerate(M)]
    assert B[2][0]<0<B[2][1]
    KK=[nz(val(K9,a)),nz(val(K9,b))]
    dotB=dot(B[2][:2],KK);zr(dotB)
    ds=[]
    for k in (0,1,2):
        E=[sum(lam[j]*T[j]**k*B[j][i]for j in range(4))-lam[i]*T[i]**(k+1)/(k+1)
          for i in range(4)]
        ds.append(E)
    for v in ds[0]+ds[1][:2]+ds[1][3:]:zr(v)
    for i in (0,1):zr(ds[2][i]-lam[2]*(S*S-2*S*T1/3)*B[2][i])
    zr(dot(ds[2][:2],KK))
    for j,c in enumerate(raw):
        row=[f-sum(B[j][i]*val(p,raw[i])for i in range(j))+
             sum(Us[k][j]*q[k][l]for k in range(6))
             for l,(f,p) in enumerate(zip(intD(D,c),zip(*D,strict=True),strict=True))]
        A.append(row+B[j][:j]);zr(sum(A[-1])-c)
    bb=[Z]*15
    for j,v in zip(OLDIDX,w0,strict=True):bb[j]=v
    bb+=lam
    assert [len(r)for r in A]==list(range(19))
    assert all(any(0 not in u-v for u,v in zip(A[i],pad(A[j],i),strict=True))
               for i in range(19)for j in range(i))
    if emit:
        print("15+4 literal strict distinct rows; raw clocks",*[s.str(19)for s in raw])
        print("all 13 assigned weights live, |weight| > .02; four raw masses positive",*[s.str(15)for s in lam])
        print("both actual opposite-feeding raw w taps",*[s.str(19)for s in B[2][:2]])
        print("old lower primitive span exactly X*J5*P1, both true reflected amplitudes zero")
        print("actual scalar degree 12 offset",xi.str(20),"; exact balanced K9 feed and d2 read")
    return A,bb,(D,q,old,mu,nod,data,EX,LP,Vs,Us,B,ds)

if __name__=="__main__":build(True)
