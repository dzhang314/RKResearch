"""Exact cubic-field ordinary and actual twin reads by independent leaf grafting."""
from early import *
from mesh import trees,n,out,Tg
from math import prod

TAIL=tuple(map(Q,('-1/2','-1/4','5/4','3/2','849/10000','2656/10000','7344/10000','9151/10000')))

def trim(p,z):
    w=list(reversed(p));m=len(w)-1
    for i in range(m):w[i+1]+=z*w[i]
    return list(reversed(w[:m])),w[-1]

def rem_ask(a,b):
    a=list(a)
    assert b[-1]==1
    for j in reversed(range(max(0,len(a)+1-len(b)))):
        v=a[j+len(b)-1]
        for i,w in enumerate(b):a[i+j]-=v*w
    assert not any(a[len(b)-1:])
    return a[:len(b)-1]

def build_mesh():
    c,receiver,hH,hE=build();zz=A(0);one=A(1)
    tail=list(map(A,TAIL));site=[zz,A(e),A(x),one,d,*tail]
    assert len(site)==13 and all(a!=b for i,a in enumerate(site)for b in site[:i])
    h=mul(list(map(A,k)),[-one,one])
    eta=lambda P:sum(a/(j+1)for j,a in enumerate(rem_ask(P,h)))
    assert all(eta([zz]*j+[one])==A(Q(1,j+1))for j in range(12))
    reference12=eta([zz]*12+[one]);assert reference12!=A(Q(1,13))
    N=nod(site)
    BB=[]
    for a in site:
        v,rr=trim(N,a)
        assert not rr
        BB.append(eta(v)/ev(deriv(N),a))
    assert all(BB)
    b=BB[:1]+[zz]*6+BB[1:]
    b[9]/=2;b.append(b[9])
    for a in tail:c.append(receiver(a)+[zz]*(len(c)-11))
    clocks=[sum(r,zz)for r in c[:7]]+site[1:]+[one]
    assert len(c)==19 and len(clocks)==len(b)==20 and clocks[9]==clocks[19]==one
    assert all(dot(b,[v**j for v in clocks])==A(Q(1,j+1))for j in range(12))
    p=[w*(one-z)for w,z in zip(b,clocks,strict=True)]
    u=out(c,b[:-1]);c.append([(q-v)/b[-1]for q,v in zip(p[:-1],u,strict=True)])
    assert out(c,b)==p and all(len(a)==i and sum(a,zz)==s for i,(a,s) in enumerate(zip(c,clocks,strict=True)))
    V=shape(c,T6)
    assert all(v[9]==v[19]for v in V.values())
    assert any(apply(c[9],v)!=apply(c[19],v)for v in V.values())
    g=eta(list(map(A,k)))
    for t,f in V.items():
        m=size(t)
        exp=lambda a:a**m/m-A(hH[t])*ev(list(map(A,k)),a)
        r=(g*A(hH[t])+b[9]*A(hE[t]))/b[-1]
        assert exp(one)-apply(c[9],f)==A(hE[t])
        assert apply(c[-1],f)==exp(one)+r
    print('Actual endpoint twins at rows 10/20; exact pooled size-six mode compensation and independently distinct responses.',flush=True)
    idx=[0,7,8,*range(10,19)];assert len(idx)==12
    nu=[zz]*20
    for i in idx:nu[i]=one/prod(clocks[i]-clocks[j]for j in idx if j!=i)
    nc=[z*q for z,q in zip(clocks,nu,strict=True)]
    return c,clocks,b,p,nu,nc,eta

def verify(P):
    A0,c,b,p,nu,nc,eta=P;U={};bb=None;ranks={};census=[0]*8
    W=[[u-v*Tg(j,z)for u,v,z in zip(out(A0,[w*s**j for w,s in zip(p,c,strict=True)]),p,c,strict=True)]
        for j in range(5)]
    for t in trees(12):
        m=n(t);v=[prod(U[s][i]for s in t)for i in range(20)]
        rb=dot(b,v)-A(Q(1,m));rp=dot(p,v)-A(Q(1,m*(m+1)))
        if m<=6:assert all(not dot(w,v)for w in W);census[0]+=1
        if m<=7:assert not rp;census[1]+=1
        if m<=8:assert not rb;census[2]+=1
        if all(n(q)<=6 for q in t):
            if m<=11:assert not rp;census[3]+=1
            assert not rb;census[4]+=1
        if m<=10:assert not dot(nu,v) and not dot(nc,v);census[5]+=1
        if m<=11:assert not dot(nu,v);census[6]+=1
        if m==9 and rb and bb is None:bb=t,rb
        if m<=11:
            ranks[t]=v
            U[t]=[m*apply(r,v)for r in A0]
        census[-1]+=1
    assert census==[37,85,200,912,1653,1205,3047,7813] and bb
    for m,r in [(6,11),(7,14),(8,15),(9,16),(10,17),(11,18)]:
        V=[v for t,v in ranks.items()if n(t)<=m]
        rect(V,[A(0)]*len(V),r,False)
    print('Independent exact cubic-field census',census,'and first-19 V6…V11 ranks 11,14,15,16,17,18.',flush=True)
    print('Exact ordinary order eight; first size-nine failure',bb,flush=True)

if __name__=='__main__':verify(build_mesh())
