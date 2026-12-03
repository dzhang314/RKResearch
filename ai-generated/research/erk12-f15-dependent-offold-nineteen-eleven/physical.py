"""Actual strict 19 real rows, not the reduced scalar feature array."""
from itertools import combinations
from sys import path
from bound_off import read,O,Z,ar
from off import P,add,card,dot,I,mul,nodal,val,jacs
path.insert(0,str(P))
import tableau as old_source
path.pop(0)
zr,nz,integ,OLDIDX=old_source.zr,old_source.nz,old_source.integ,old_source.OLDIDX

def build(emit=False):
    t,G=read()
    rs,a,x,y,b,w,theta=t
    h,e,z=G["old"][-4:-1]
    old=G["old"]
    raw=G["raw"]
    lam=G["lam"]
    # The preceding published variable physical front implements precisely
    # these pLo, pSrc and strict htaps. Only its source of parameters changes.
    def provide(emit=False):
        return [rs,a,x,y,b,h,e,w,theta,lam[0],Z],G
    prior=old_source.read
    old_source.read=provide
    try:
        A,D,Q,literal,_,U,LP=old_source.front(False)
    finally:
        old_source.read=prior
    for x,y in zip(literal,old,strict=True):
        zr(x-y)
    Cs=[card(raw,i)for i in range(4)]
    def V(L):
        return [I(mul(L,c),O,O)/f for c,f in zip(Cs,lam,strict=True)]
    VL=[V(L)for L in LP]
    DL=[[q-val(L,x)for x,q in zip(raw,vs,strict=True)]for L,vs in zip(LP,VL,strict=True)]
    T=[O-x for x in raw]
    M=[[Z]*4 for _ in range(4)]
    M[2][0],M[2][1],M[1][0]=G["m"]
    for j in range(3):M[3][j]=T[j]-sum(M[i][j]for i in range(3))
    N=[[v*ll/r for v,ll in zip(row,lam,strict=True)]for row,r in zip(M,lam,strict=True)]
    ds=[[sum(lam[i]*T[i]**j*N[i][k]for i in range(4))-lam[k]*T[k]**(j+1)/(j+1)
         for k in range(4)]for j in range(5)]
    for v in ds[0]:zr(v)
    for v in ds[1][:2]+ds[1][3:]:zr(v)
    nz(ds[1][2])
    nu=N[2][:2]
    prop=lam[2]*T[2]*(T[2]-2*T[1]/3)
    for a0,b0 in zip(ds[2][:2],nu,strict=True):zr(a0-prop*b0)
    nz(nu[0]);nz(nu[1]);nz(N[1][0]);nz(prop)

    vals=old+raw[:2]+[O]
    mass=[I(card(vals,i),O,O)for i in range(len(vals))]
    zr(mass[9]-lam[0]);zr(mass[10]-lam[1]);zr(mass[11]-lam[3])
    wt=[Z]*15
    for i,m in zip(OLDIDX,mass[:9],strict=True):wt[i]=m
    wt[14]-=lam[2]
    W=wt+lam
    assert all(0 not in W[i]for i in set(OLDIDX+tuple(range(15,19))))
    def quadr(f):
        return dot(mass,[val(f,c)for c in vals])
    for j in range(14):
        v=G["e12"] if j==12 else G["e13"] if j==13 else Z
        zr(quadr([Z]*j+[O])-O/(j+1)-v)

    vv=G["v"]
    K0=[val(G["K9"],x)for x in raw[:3]]
    for i in range(3):
        zr((raw[i]-G["gamma"])*vv[i]-K0[i])
        zr(dot(N[i][:3],vv)-G["tau"]*K0[i]-G["sig"]*vv[i])
    zr(dot(ds[3][:3],vv)+13*G["e12"]/36)
    zr(dot(nu,vv[:2]))
    assert all(0 not in v for v in vv[:2])
    for j,L in enumerate(G["pLo"]):
        u=V(L)
        for i,v in enumerate(u[:3]):zr(v-(vv[i] if j else Z))
        for k in range(6):
            zr(dot(lam,[x**k*v for x,v in zip(raw,u,strict=True)])-quadr([Z]*k+L))

    L=G["LP"]
    for j in range(4):
        zr(V(L[j])[2])
    FN=lambda L:dot(nu,V(L)[:2])
    for j in range(2):
        zr(FN(L[j]))
    nz(FN(L[2]))
    R=add(L[3],[G["k0"]*v for v in L[2]])
    zr(FN(R)+(O/9-G["tau"])*dot(nu,K0[:2]))

    for i,c in enumerate(raw):
        row=[v-sum(N[i][j]*val(p,raw[j])for j in range(i))+
                 sum(DD[i]*qq[l]for DD,qq in zip(DL,Q,strict=True))
             for l,(v,p) in enumerate(zip(integ(D,c),zip(*D,strict=True),strict=True))]
        A.append(row+N[i][:i]);zr(sum(A[-1])-c)
    assert [len(r)for r in A]==list(range(19))
    assert all(any(0 not in x-y for x,y in zip(A[j]+[Z]*(i-j),A[i],strict=True))
               for j,i in combinations(range(19),2))
    assert min(abs(W[i]).lower()for i in OLDIDX+tuple(range(15,19)))>ar("1e-4")
    if emit:
        print("19 strict distinct rows, 12 scalar labels; literal off-old a,b and still two separate w rows")
        print("13 actual nonzero weights; signs", "".join("+" if W[i]>0 else "-" for i in OLDIDX+tuple(range(15,19))))
        print("actual order-eleven raw adjoints, true lower six pure marks, high w and mixed nu payments")
        print("live epsilon12 and separated next paired high read",G["e12"].str(19),FN(L[2]).str(19))
    return A,W,(D,Q,old,raw,lam,N,ds,G)

if __name__=="__main__":build(True)
