"""Actual seven-old literal interpolation avoiding a prescribed full cubic frame."""
import os,sys
from pathlib import Path
from hashlib import sha256
root=Path(os.getenv('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
base=root/'erk12-f8-triple-shared-rankdrop-eleven'
assert sha256((base/'verify.py').read_bytes()).hexdigest()=='ec840fd4d1551acd50ecbba7a54a1442b758acddfc50109a9e333720590b381a'
assert sha256((base/'old.py').read_bytes()).hexdigest()=='3ee453e0333a92e552abcc1bf170934ebace0bf72323800c4862f3d03ddbedb3'
sys.path.insert(0,str(base))
from verify import *

def arank(A):
    """Exact row rank without relying on truthiness of the backend."""
    R=[list(r)for r in A];kk=0
    if not R:return 0
    for j in range(len(R[0])):
        u=next((i for i in range(kk,len(R))if R[i][j]!=AZ),None)
        if u is None:continue
        R[kk],R[u]=R[u],R[kk]
        rr=[v/R[kk][j]for v in R[kk]]
        for i in range(kk+1,len(R)):R[i]=plus(R[i],rr,-R[i][j])
        kk+=1
        if kk==len(R):break
    return kk

def ingress():
    pq,aq,bq,tq,rq=Q(13,50),Q(1,25),Q(13,100),Q(29,50),Q(37,50)
    L0,_,_,_,nu0,_,_=construct(aq/pq,bq/pq,tq/pq,Q(9049,16336))
    norm=L0[:5]
    nu=cast(nu0)
    L=[[cast(pq*u)for u in row]for row in norm]
    c=[sum(u,AZ)for u in L];d=[qdot(u,c)-x*x/2 for u,x in zip(L,c)]
    p,t,r=map(cast,(pq,tq,rq))
    assert c==[AZ,cast(aq),cast(bq),p,p]
    wd=scalar_rule()
    livei=[3,4,5,1,2,7,8,6]
    y=[YY[i]for i in livei];w=[wd[i]for i in livei]
    assert y[:3]==[p,t,r]
    R=[AO/(w[i]*y[i]*(y[i]-1)*E(nod(z for j,z in enumerate(y)if i!=j),y[i]))for i in range(len(y))]
    Z1=[(r0/R[0])*(t-q)/(t-p)for r0,q in zip(R,y)]
    Z2=[(r0/R[1])*(q-p)/(t-p)for r0,q in zip(R,y)]
    assert all(z[0]==a and z[1]==b for z,a,b in ((Z1,AO,AZ),(Z2,AZ,AO)))
    assert all(qdot([v*xx*(xx-1)*xx**j for v,xx in zip(w,y)],z)==AZ for j in range(6)for z in (Z1,Z2))
    Trow=[cast(pq*v)for v in L0[5]]
    cp=[x**3 for x in c];cd=[x*z for x,z in zip(c,d)]
    dp0=(qdot(L[3],cp)+qdot(L[4],cp))/2-p**4/4
    dp1=(qdot(L[3],cd)+qdot(L[4],cd))/2
    dt0=qdot(Trow,cp)-t**4/4;dt1=qdot(Trow,cd)
    assert dp1!=AZ and dt0==nu*dp0 and dt1==nu*dp1 and nu!=AZ
    print('old cubic primitive action dependent, with exact live nu',nu0,flush=True)
    L.append(Trow);c.append(t);d.append(AZ)
    Rrow=[[AO]*6,c,[x*x for x in c],d,[x**3 for x in c],[x*z for x,z in zip(c,d)]]
    rh=[r,r*r/2,r**3/3,AZ,r**4/4+Z1[2]*dp0+Z2[2]*dt0,Z1[2]*dp1+Z2[2]*dt1]
    assert arank(Rrow)==6
    Rrow=lin(Rrow,rh)[1]
    L.append(Rrow);c.append(r);d.append(AZ)
    assert c==[sum(v,AZ)for v in L]
    D=[[AZ]*7 for j in range(4)]
    for k,x in enumerate([AZ,p,t,r]):
        nn=nod(z for j,z in enumerate([AZ,p,t,r])if j!=k)
        nn=[f/E(nn,x)for f in nn]
        jj=[(0,AO)] if k==0 else ([(3,AO/2),(4,AO/2)] if k==1 else ([(5,AO)]if k==2 else [(6,AO)]))
        for j,b in jj:
            for m,a0 in enumerate(nn):
                D[m][j]+=a0*b
    U={():([AO]*7,[AO])};Vs={}
    for j in range(1,5):
        for g in product('LY',repeat=j):
            v,f=U[g[1:]]
            U[g]=([qdot(row,v)for row in L],J(f))if g[0]=='L' else ([x*z for x,z in zip(c,v)],[AZ]+f)
            v,f=U[g];sig=plus(f,[qdot(row,v)for row in D],-AO)
            if j<=3:assert not any(sig),g
            else:Vs[g]=sig
    low=[d0 for k,(d0,f)in U.items()if len(k)<=3]
    lrank=arank(low)
    assert lrank==6
    c4=[x**4 for x in c]
    assert arank(low+[c4])==7
    mu=lin(low+[c4],[AZ]*len(low)+[AO])[1]
    m=lambda x:qdot(mu,x)
    M1=plus([(a+b)/2 for a,b in zip(extend(L[3],7),extend(L[4],7))],[E(J(poly),p)for poly in zip(*D)],-AO)
    M2=plus(L[5],[E(J(poly),t)for poly in zip(*D)],-AO)
    M3=plus(L[6],[E(J(poly),r)for poly in zip(*D)],-AO)
    difference=plus(M2,M1,-nu)
    tau=qdot(difference,c4)
    assert tau!=AZ and difference==[tau*v for v in mu]
    assert arank([M1,M2])==2
    print('true proportionality stops at cubic: the full old M_p,M_t have distinct independent quartic actions',flush=True)
    th_r=plus(plus(M3,M1,-Z1[2]),M2,-Z2[2])
    assert all(qdot(th_r,u)==AZ for u in low)
    kr=qdot(th_r,c4)
    assert th_r==[kr*v for v in mu]
    vr=arank(list(Vs.values()))
    cr=arank([sig for g,sig in Vs.items()if g[0]=='Y'])
    aug=arank([sig+[m(U[g][0])]for g,sig in Vs.items()])
    assert (cr,vr,aug)==(1,2,3)
    print('genuine old7 cubic rank',lrank,'quartic read vector rank',arank(low+[U[g][0]for g in Vs]),
          'leading excess rank',cr,'total excess rank',vr,'augmented latent rank',aug,
          'actual old r pays low scalar profiles; nonzero independent quartic action at c^4',flush=True)
    return L,D,U,Vs,mu,M1,M2,kr,Z1,Z2,w,y,livei

if __name__=='__main__':ingress()
