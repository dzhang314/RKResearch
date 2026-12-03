"""Actual strict physical rows with a true old-b contact."""
from itertools import combinations
from sys import path
from bound_second import read,O,Z,ar
from second import P,add,card,dot,I,mul,nodal,scale,val
path.insert(0,str(P))
import tableau as base
path.pop(0)
zr,nz,integ,OLDIDX=base.zr,base.nz,base.integ,base.OLDIDX

def build(emit=False):
    t,G=read()
    rs,b,x,y,a,h,w,theta=t
    e,z=G["e"],G["z"]
    spaces=G["old"];raw=G["raw"];lam=G["lam"]
    def rows(emit=False):
        return [rs,b,x,y,a,h,e,w,theta,lam[0],Z],G
    saved_read=base.read
    base.read=rows
    try:
        A,D,Q,old,_,U,LP=base.front(False)
    finally:
        base.read=saved_read
    for i,c in enumerate(spaces):zr(c-old[i])
    RC=[card(raw,i)for i in range(4)]
    V=lambda L:[I(mul(L,C),O,O)/x for C,x in zip(RC,lam,strict=True)]
    vals=[V(L)for L in LP]
    diffs=[[v-val(L,c)for v,c in zip(d,raw,strict=True)]for d,L in zip(vals,LP,strict=True)]
    T=[O-c for c in raw]
    M=[[Z]*4 for _ in range(4)]
    M[2][0],M[2][1],M[1][0]=G["m"]
    for i in range(3):M[3][i]=T[i]-sum(M[j][i]for j in range(3))
    N=[[v*lam[j]/lam[i]for j,v in enumerate(r)]for i,r in enumerate(M)]
    ds=[[sum(lam[j]*T[j]**k*N[j][i]for j in range(4))-lam[i]*T[i]**(k+1)/(k+1)
         for i in range(4)]for k in range(5)]
    for q in ds[0]:zr(q)
    zr(ds[1][0]);nz(ds[1][1]);nz(ds[1][2]);zr(ds[1][3])
    zr(ds[2][0]);zr(ds[2][3])
    zr(dot(ds[1],[q[0]for q in N]))
    zr(ds[3][0]-G["d3a"])
    zr(ds[3][0]*G["v"][0]+13*G["eps"][0]/36)

    mesh=old+[a,O]
    mass=[I(card(mesh,i),O,O)for i in range(11)]
    zr(mass[9]-lam[0]);zr(mass[10]-lam[3])
    W=[Z]*15
    for i,ll in zip(OLDIDX,mass[:9],strict=True):W[i]=ll
    W[8]-=lam[1]
    W[14]-=lam[2]
    W+=lam
    for j in range(14):
        d=G["eps"][j-12] if j>=12 else Z
        zr(dot(mass,[x**j for x in mesh])-O/(j+1)-d)
    assert all(0 not in W[i]for i in OLDIDX+tuple(range(15,19)))

    for j,L in enumerate(G["pLo"]):
        V0=V(L)
        for i,q in enumerate(V0[:3]):zr(q-(G["v"][i] if j else Z))
        for k in range(6):
            zr(dot(lam,[c**k*u for c,u in zip(raw,V0,strict=True)])-dot(mass,[c**k*val(L,c)for c in mesh]))
    for L in G["LP"]:zr(dot(ds[1],V(L)))
    for L in G["LP"][:2]:zr(V(L)[1])
    nz(V(G["LP"][2])[1])
    zr(V(add(G["LP"][3],scale(G["LP"][2],G["l7"]-G["K5"][4])))[1]-N[1][0]*G["v"][0])

    for i,c in enumerate(raw):
        row=[f-sum(N[i][j]*val(p,raw[j])for j in range(i))+
                 sum(W[i]*q[k]for W,q in zip(diffs,Q,strict=True))
             for k,(f,p) in enumerate(zip(integ(D,c),zip(*D,strict=True),strict=True))]
        A.append(row+N[i][:i]);zr(sum(A[-1])-c)
    assert [len(r)for r in A]==list(range(19))
    assert all(any(0 not in x-y for x,y in zip(A[j]+[Z]*(i-j),A[i],strict=True))
               for j,i in combinations(range(19),2))
    if emit:
        print("19 strict distinct actual rows, 11 labels, b/u and w/w are literal separate contacts")
        print("13 nonzero assigned output weights signs","".join("+" if W[i]>0 else "-" for i in OLDIDX+tuple(range(15,19))))
        print("actual d1/d2 structure, compensated a column, true six lower pure marks and higher b/eta gates paid")
        print("true next original b residual",V(G["LP"][2])[1].str(19))
    return A,W,(D,Q,old,raw,lam,N,ds,G)

if __name__=="__main__":build(True)
