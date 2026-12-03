"""Attach actual raw rows and signed x contact in the exact old cubic field."""
from bad_ingress import (construct,K,Z,O,q,pad,add,sc,val,I,mul,pol,card,dot,
    solve,rnk,poly,lo,hi)

def divide(p,at):
    p=list(p)
    out=[Z]*(len(p)-1)
    for j in range(len(p)-2,-1,-1):
        out[j]=p[j+1]
        p[j]+=at*out[j]
    return out,p[0]

def sign(t):
    if not t:return 0
    coeff=t.to_list()
    a,b=lo,hi
    for step in range(200):
        u=v=0
        for k in coeff:
            prod=(u*a,u*b,v*a,v*b)
            u,v=min(prod)+k,max(prod)+k
        if u>0:return 1
        if v<0:return -1
        mid=(a+b)/2
        if poly.eval(mid)>0:b=mid
        else:a=mid
    raise AssertionError("unknown algebraic sign")

def build(emit=False):
    A,D,Q,ids,old,Y,marker=construct(False)
    at=2;z=old[3]
    raw=[q(1,10),q(7,10),z,q(4,5),q(3,5),q(1,4),O]
    assert len({tuple(v.to_list())for v in old+raw})==12
    assert [v for v in raw if v in old]==[z]
    W=old+[v for v in raw if v!=z]
    wb=[I(card(W,i))for i in range(len(W))];assert all(wb)
    b=[Z]*12
    for j,v in zip(ids,wb[:6],strict=True):b[j]=v
    split=-(sign(b[9])*b[9]+O)
    lam=[split if c==z else wb[W.index(c)]for c in raw]
    b[9]-=split
    b+=lam
    assert sign(b[9])==1 and sign(split)==-1 and b[9]+split==wb[3]
    assert all(lam)
    for j in range(12):assert dot(wb,[c**j for c in W])==O/q(j+1)
    epsilon=dot(wb,[c**12 for c in W])-O/13
    tf=[O-c for c in raw]
    tw=[Z,O,-O]
    ip=lambda p,r:I(mul(tw,mul(p,r)))
    R6=pol(raw[:6]); R7=pol(raw)
    U5=Y["U5"]; R4z,err=divide(U5,z);assert err==Z
    assert ip(R4z,R6)==epsilon
    L=Y["L"]; ell=[p[1:]for p in L]
    w0=q(-1,3)
    a0=divide(R6,w0)[0]
    cols=[sc(divide([Z]*j+[O],w0)[0],-O)for j in range(1,5)]
    a_cols=[[Z]*5]+cols
    mat0=[[ip(f,[Z]*j+[O])for j in range(5)]for f in ell[:2]]
    mat0+=[[w0**j for j in range(5)],[ip(U5,p)for p in a_cols],[Z]*4+[O]]
    U=solve(mat0,[Z,Z,val(R6,w0),epsilon-ip(U5,a0),O])
    u=U[4];assert u
    Q5,err=divide(add(R6,sc(U,-O)),w0)
    assert err==Z and Q5[5]==O and len(Q5)==6
    assert ip(U5,Q5)==epsilon and ip(U5,U)==Z
    E=[t*val(Q5,c)for t,c in zip(tf,raw,strict=True)];assert all(E[:6]) and not E[-1]
    chi=-tf[5]**2/(2*E[5]);e=sc(E,chi)
    eta=[v*l for v,l in zip(e,lam,strict=True)]
    k6=[c*val(U5,c)for c in raw]
    assert k6[2]==Z and all(k6[i] for i in range(6)if i!=2)
    for j in range(2):assert dot(eta,[c**j*v for c,v in zip(raw,k6,strict=True)])==Z
    R7p=[q(j)*R7[j]for j in range(1,8)]
    z0=[O/val(R7p,c)for c in raw]
    z1=[c*v for c,v in zip(raw,z0,strict=True)]
    V=[]
    for i,p in enumerate(L):
        g0=[I(mul(card(raw,j),p))for j in range(7)]
        if i<2:
            amt=ip(Q5,ell[i])
            g=add(g0,sc(z0,amt))
        else:
            em=[e,[c*v for c,v in zip(raw,e,strict=True)]]
            amt,bm=solve([[dot(v,x)for x in (z0,z1)]for v in em],[-dot(v,g0)for v in em])
            assert bm==ip(U,ell[2])/u and bm
            g=add(g0,add(sc(z0,amt),sc(z1,bm)))
        for j in range(6 if i<2 else 5):
            assert dot(g,[c**j for c in raw])==I([Z]*j+p)
        for j in range(2):assert dot(g,[ee*c**j for ee,c in zip(e,raw,strict=True)])==Z
        V.append([v/l for v,l in zip(g,lam,strict=True)])
    assert rnk([s[:6]for s in [k6,V[0],V[1]]])==2
    Sp=[k6,V[0]]
    assert rnk([s[:6]for s in Sp])==2
    # M is the actual causal normalized raw matrix with column mass ratios.
    M=[[Z]*7 for _ in range(7)]
    a5=-tf[5]**3/(3*e[5])
    M[5][4]=(tf[4]**2/2+e[4])/tf[5]
    a4=(M[5][4]*tf[5]**2-tf[4]**3/3)/e[4]
    a1=lambda c:a4+(a5-a4)*(c-raw[4])/(raw[5]-raw[4])
    for i in (2,3):
        jjs=(i+1,i+2)
        s0=solve([[tf[j]**k for j in jjs]for k in (1,2)],
                 [tf[i]**2/2+e[i],tf[i]**3/3+e[i]*a1(raw[i])])
        for j,v in zip(jjs,s0,strict=True):M[j][i]=v
    K=[[u*li for u,li in zip(s,lam,strict=True)]for s in Sp]
    re=[-sum((s[i]*sum((e[j]*M[j][i]for j in range(i+1,6)),Z)
                        for i in range(2,6)),Z)for s in K]
    en=solve([s[:2]for s in K],re)
    for i in range(2):
        jjs=list(range(i+1,i+4))
        xs=solve([[tf[j]for j in jjs],[tf[j]**2 for j in jjs],[e[j]for j in jjs]],
                 [tf[i]**2/2+e[i],tf[i]**3/3+e[i]*a1(raw[i]),en[i]])
        for j,v in zip(jjs,xs,strict=True):M[j][i]=v
    for i in range(6):M[6][i]=tf[i]-sum((M[j][i]for j in range(i+1,6)),Z)
    N=[[M[j][i]*lam[i]/lam[j]for i in range(7)]for j in range(7)]
    assert all(N[at][:at])
    ds=[[sum((lam[j]*tf[j]**r*N[j][i]for j in range(7)),Z)-lam[i]*tf[i]**(r+1)/(r+1)
         for i in range(7)]for r in range(4)]
    assert ds[0]==[Z]*7 and ds[1]==eta and ds[2]==[u*a1(v)for u,v in zip(eta,raw,strict=True)]
    RN=[sum((eta[j]*N[j][i]for j in range(7)),Z)for i in range(7)]
    assert all(dot(RN,p)==Z for p in [k6,*V[:2]])
    Dc=list(zip(*D,strict=True))
    full=A[:]
    for i,c in enumerate(raw):
        adj=[u[i]-val(p,c)for u,p in zip(V,L,strict=True)]
        rr=[I(p,c)-sum((N[i][j]*val(p,raw[j])for j in range(i)),Z)
            +dot(adj,[u[k0]for u in Q]) for k0,p in enumerate(Dc)]
        full.append(rr+N[i][:i])
        assert sum(full[-1],Z)==c
    assert [len(r)for r in full]==list(range(19))
    assert len({tuple(tuple(e.to_list())for e in pad(r,19))for r in full})==19
    diff=dot(eta,[c*c*p for c,p in zip(raw,k6,strict=True)])
    assert diff
    if emit:
        print("literal 19 distinct strict rows and exact signed earlier x contact; two earlier raw feeds live")
        print("actual monic raw adjoint degree six; seven nonzero raw masses and six live adjoint entries")
        print("earlier contact scalar norm r_x(R6) earned separately; exact nontruthful h, all through-5 and through-4 primitive budgets")
        print("actual size-seven paid basis rank 2, true d0,d1,d2 and eta N payments, original eta C²K6 order-11 failure")
    return full,b,dict(raw=raw,old=old,ids=ids,D=D,Q=Q,ds=ds,contact=at+12,oldcontact=9)

if __name__=="__main__":build(True)
