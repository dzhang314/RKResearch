"""Literal seven-raw attachment with a risen genuinely nonzero fourth high mark."""
from front import *
def suff_mom(ra,ep,T,eta,W,M,N,k,V):
    lam=W[-7:]
    ds=[[sum(lam[j]*T[j]**r*N[j][i] for j in range(7))-lam[i]*T[i]**(r+1)/(r+1)for i in range(7)]for r in range(5)]
    for x in ds[0]:zr(x)
    for a,b in zip(ds[1],eta+[Z],strict=True):zr(a-b)
    U=[[dot(eta,[ra[i]**r*w[i]for i in range(6)])for w in [k,*V]]for r in range(4)]
    for z in sum(U[:3],[])+U[3][:-1]:zr(z)
    nz(U[3][-1])
    for v in (k,*V[:2]):
        zr(dot(ds[2][:6],v[:6]))
        zr(sum(eta[i]*dot(N[i][:6],v[:6])for i in range(6)))
    assert not ep.contains(0)
    return ds,U[3][-1]
def build(emit=False,which=2,ref=None,mu=None,raw_order=None):
    F=geom(which=which)
    old=F["old"];Tpoly=F["T"];L=F["L"];Q3=F["Q3"];K=F["K6"];eps=F["eps"]
    if ref is None:ref=list(map(A,(".14",".57","1.25")))
    if mu is None:mu=A("1e-5")
    def Wm(p,j=0):return I(mul([Z]*j+Tpoly,p),O)
    m0,m1,m2=([Wm(L0,k)for L0 in L[:2]]for k in range(3))
    w=nz(det2(m0,m1))
    D2=[-det2(m2,m1)/w,-det2(m0,m2)/w,O]
    for L0 in L[:2]:zr(Wm(mul(D2,L0)))
    zr(Wm(mul(D2,K)))
    high=nz(Wm(mul(D2,L[2])))
    for q in (F["f"],O/2,1-F["f"]):nz(val(D2,q))
    C3=poly(ref,O)
    R6=add(mul(Q3,C3),sc(D2,nz(mu)))
    def bs(q):
        lo=Q(q.mid().str(18,radius=False))-Q("0.002")
        hi=lo+Q("0.004")
        return rat_root(R6,lo,hi,690)
    roots=[bs(q)for q in (F["f"],ref[0],O/2,ref[1],1-F["f"],ref[2])]
    if raw_order is None:raw_order=range(6)
    raw=[roots[i]for i in raw_order]+[O]
    nodes=old+raw; T=[O-x for x in raw];E=mul(Tpoly,Q3)
    W=[I(P,O)+eps*P[-1]for j in range(13)for P in [card(nodes,j)]]
    lam=W[6:]; [nz(v)for v in W]
    for r in range(13):zr(dot(W,[c**r for c in nodes])-O/(r+1)-(eps if r==12 else Z))
    RC=[card(raw,j) for j in range(7)]
    V=[[I(mul(F0,P),O)/l for P,l in zip(RC,lam,strict=True)]for F0 in L]
    k=[val(K,x)for x in raw[:6]]
    Chi=-T[5]**2/(2*nz(val(E,raw[5])))
    e=[nz(Chi*val(E,x))for x in raw[:6]]+[Z]
    eta=[lam[i]*e[i]for i in range(6)]
    M=[[Z]*7 for _ in range(7)]
    M[5][4]=(T[4]**2/2+e[4])/nz(T[5])
    h5=2*T[5]/3
    beta=(((T[5]**2*M[5][4]-T[4]**3/3)/e[4])-h5)/nz(raw[4]-raw[5])
    r=[(h5+beta*(c-raw[5]))*d for c,d in zip(raw,e,strict=True)]
    gP=nz(det2([T[4],T[4]**2],[T[5],T[5]**2]))
    for i in (2,3):
        B=[T[i]**2/2+e[i],T[i]**3/3+r[i]]
        M[4][i]=det2(B,[T[5],T[5]**2])/gP
        M[5][i]=det2([T[4],T[4]**2],B)/gP
    gcd=nz(det2(k[:2],V[0][:2]))
    D=[k,V[0][:6]]
    U=[[d[i]*lam[i]for i in range(2)]for d in D]
    rem=[-sum(lam[i]*v[i]*sum(e[j]*M[j][i] for j in range(i+1,6))for i in range(2,6))for v in D]
    g=[det2(rem,[U[0][1],U[1][1]])/nz(det2(U[0],U[1])),
       det2([U[0][0],U[1][0]],rem)/nz(det2(U[0],U[1]))]
    Z3=[[T[j]for j in (3,4,5)],[T[j]**2 for j in (3,4,5)],[e[j]for j in (3,4,5)]]
    dp=nz(det3(Z3))
    for i in range(2):
        for j,a in zip((3,4,5),solve3(Z3,[T[i]**2/2+e[i],T[i]**3/3+r[i],g[i]]),strict=True):M[j][i]=a
    for i in range(6):M[6][i]=T[i]-sum(M[j][i]for j in range(i+1,6))
    N=[[l0*v/l1 for v,l0 in zip(row,lam,strict=True)]for row,l1 in zip(M,lam,strict=True)]
    ds,vh=suff_mom(raw,eps,T,eta,W,M,N,k,V)
    zr(vh+Chi*mu*high)
    G=[pad(F["D"][i],12)for i in range(6)]
    Lo=F["L"]; Qs=F["Q"]; H=list(zip(*G,strict=True))
    A0=F["A"][:]
    for j,c in enumerate(raw):
        delta=[v[j]-val(f,c)for f,v in zip(Lo,V,strict=True)]
        row=[I(D0,c)-sum(N[j][i]*val(D0,raw[i])for i in range(j))+sum(v*q[k0]for v,q in zip(delta,Qs,strict=True))
             for k0,D0 in enumerate(H)]
        A0.append(row+N[j][:j])
        zr(sum(A0[-1])-c)
    b=[Z]*12
    for j,m in zip(F["phys"],W[:6],strict=True):b[j]=m
    b+=lam
    assert [len(row)for row in A0]==list(range(19))
    for j,row in enumerate(A0):
        for i in range(j): assert any(0 not in a-s for a,s in zip(row,pad(A0[i],j),strict=True)),(i,j)
    if emit:
        print("actual 19 strict distinct rows, 13 individually nonzero masses and six live off-old adjoint entries")
        print("min scalar gap",min(abs(nodes[j]-nodes[i]).lower()for i,j in combinations(range(13),2)).str(10))
        print("min nonzero mass, min nonzero eta",min(abs(v).lower()for v in W).str(10),min(abs(v).lower()for v in eta).str(10))
        print("fourth high mark",vh.str(20),"and exact four lower and bush marks")
        print("low raw donor minor and actual later column pivot",gcd.str(19),dp.str(19))
        print("raw clocks",*[c.str(12)for c in raw])
    F.update(raw=raw,W=W,lam=lam,N=N,M=M,eta=eta,ds=ds,V=V,k=k,R6=R6,Chi=Chi,D2=D2)
    return A0,b,F

if __name__=="__main__":build(True)
