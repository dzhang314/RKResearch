"""Exact rational physical grade-six onset mesh and independent leaf-graft verifier."""
from ingress import *
from functools import lru_cache
from math import prod
try:
    from flint import fmpq as _q
except ImportError:
    _q=Q

def q(n=0,d=None):
    return _q(str(n)) if d is None else _q(n,d)

@lru_cache(None)
def n(t):return 1+sum(map(n,t))

def graft(t):
    yield tuple(sorted((*t,())))
    for i,s in enumerate(t):
        for a in graft(s):yield tuple(sorted((*t[:i],a,*t[i+1:])))

def trees(m):
    group=[()]
    for k0 in range(m):
        yield from group
        if k0+1<m:group=sorted({v for t in group for v in graft(t)})

def out(A,w):
    assert len(A)==len(w)
    return [sum(w[i]*A[i][j]for i in range(j+1,len(A)))for j in range(len(A))]

def integ(a):return sum(v/(i+1)for i,v in enumerate(a))

def remainder(a,b):
    _,r=pdiv(a,b)
    return r

def linquot(a,s):
    b,r=pdiv(a,[-s,q(1)])
    assert not any(r)
    return b

def reference():
    J0=list(map(q,J));k0=[q(0)]+J0;h0=mul(k0,[q(-1),q(1)])
    f=list(map(q,F));pp=q(pole)
    v=ev(h0,pp)
    assert v
    fi=xy(linquot(add([v],xy(h0,-1)),pp),1/v)
    assert add(remainder(mul(f,fi),h0),[q(-1)])==[q(0)]*len(h0[:-1])
    def eta(poly):return integ(remainder(poly,h0))
    def mu(poly):return eta(mul(fi,poly))
    assert all(eta([q(0)]*j+[q(1)])==q(1,j+1)for j in range(12))
    w1=integ(xy(k0,1/ev(k0,q(1))))
    assert w1==q(1,42)
    return h0,f,mu,w1

def mesh(es):
    h0,f,mu,w1=reference();B=q(1)
    es=list(map(q,es));N=nod(es);Np=deriv(N)
    assert len(es)==len(set(map(str,es)))==14
    vv=[ev(f,s)for s in es]
    assert all(vv) and all(ev(Np,s)for s in es)
    b=[v*mu(linquot(N,s))/ev(Np,s)for s,v in zip(es,vv,strict=True)]
    assert all(b)
    def ward(c):return ev(list(map(q,k)),c)/ev(f,c)
    gamma=w1*ward(B); assert gamma
    H1=[(s-1)*ward(s)for s in es]
    K1=[ward(s)for s in es]
    K1[-1]-=gamma/b[-1]
    assert K1[-1] and all(sum(bi*si**j*ai for ai,bi,si in zip(m,b,es,strict=True))==0
        for m in (H1,K1)for j in range(6))
    assert all(dot(b,[s**j for s in es])==q(1,j+1)for j in range(12))
    assert all(dot(b,[s**j/v for s,v in zip(es,vv,strict=True)])==mu([q(0)]*j+[q(1)])for j in range(14))
    return b,gamma,f

TAIL=tuple(map(Q,('-1/2','-1/4','5/4','3/2','849/10000','2656/10000','7344/10000','9151/10000')))
def tableau(tail=TAIL):
    Aq,D=literal();F6=shape(Aq,T6);A=[list(map(q,s))for s in Aq]
    es=[0,e,x,y,d,*tail,1]; b,gamma,f=mesh(es)
    def raw(c):
        ans=solve(F6,[c**size(t)/size(t)-K(c)*ev(D[t],c)for t in F6],11)
        return list(map(q,ans))
    for a in es[:5]:
        i=[0,7,8,9,10][es.index(a)]
        assert raw(a)==A[i]+[q(0)]*(11-i)
    # Verify analytic degree≤7 description of the common decoder: each target
    # has this numerator degree and is solved against the same rank-11 system.
    K0=list(map(q,k))
    assert all(not any(u) for t,u in D.items()if size(t)<=5)
    for a in tail:A.append(raw(a)+[q(0)]*(len(A)-11))
    c=[sum(a,q(0))for a in A[:7]]+list(map(q,es[1:]));b=b[:1]+[q(0)]*6+b[1:]
    p=[(1-ca)*w for ca,w in zip(c,b,strict=True)]
    provisional=raw(Q(1))+[q(0)]*8
    pre=out(A,b[:-1]);A.append([(s-t)/b[-1]for s,t in zip(p[:-1],pre,strict=True)])
    assert all(len(a)==i for i,a in enumerate(A))
    assert all(sum(a,q(0))==r for a,r in zip(A,c,strict=True)) and out(A,b)==p
    ne=[0,*range(7,19)];nu0=[q(0)]*20
    for i in ne:nu0[i]=ev(f,c[i])/prod(c[i]-c[j]for j in ne if i!=j)
    nu1=[w*s for w,s in zip(nu0,c,strict=True)]
    assert all(nu0[i] for i in ne) and nu0[0] and nu1[7] and not nu1[0]
    FV=shape(A,T6);dp=[a-z for a,z in zip(A[-1],provisional,strict=True)]
    assert all(dot(v[:-1],dp)==gamma*ev(list(map(q,D[t])),q(1))/b[-1]for t,v in FV.items())
    print('Fourteen rational effective sites, all masses live; terminal correction and two paid size-six modes exact.',flush=True)
    return A,c,b,p,nu0,nu1

Tg=lambda j,z:(1-z)*sum((i+1)*z**i for i in range(j+1))/((j+1)*(j+2))

def check(T):
    A,c,b,p,nu0,nu1=T;U={};W=[];rank_basis={};dims=[None]*13
    cnt=[0]*8;bad=None;firstW=[None]*5;counts=[0]*13;caps={6:11,7:14,8:15,9:16,10:17,11:18}
    for j in range(5):
        W.append([u-w*Tg(j,z)for u,w,z in zip(out(A,[w*s**j for w,s in zip(p,c,strict=True)]),p,c,strict=True)])
    for t in trees(12):
        z=n(t);counts[z]+=1
        vv=[prod(U[s][i]for s in t)for i in range(20)]
        bz=dot(vv,b)-q(1,z);pz=dot(vv,p)-q(1,z*(z+1))
        if z<=6:
            assert all(dot(w,vv)==0 for w in W)
            cnt[0]+=1
        if z<=7:
            assert pz==0
            cnt[1]+=1
            if z==7:
                for j,w in enumerate(W):
                    res=dot(w,vv)
                    if res and firstW[j] is None:firstW[j]=(t,res)
        if z<=8:assert bz==0;cnt[2]+=1
        if all(n(s)<=6 for s in t):
            if z<=11:assert pz==0;cnt[3]+=1
            assert bz==0;cnt[4]+=1
        if z<=10:
            assert not dot(nu0,vv) and not dot(nu1,vv)
            cnt[5]+=1
        if z<=11:assert not dot(nu0,vv);cnt[6]+=1
        if z==9 and bz and bad is None:bad=t,bz
        if z<=11:
            if len(rank_basis)<caps.get(z,11):
                v=list(map(q,vv[:-1]))
                for i,u in sorted(rank_basis.items()):
                    if v[i]:v=[a-v[i]*b for a,b in zip(v,u,strict=True)]
                r=next((i for i,x0 in enumerate(v)if x0),None)
                if r is not None:rank_basis[r]=[u/v[r]for u in v]
            dims[z]=len(rank_basis)
            U[t]=[z*dot(a,vv[:i])for i,a in enumerate(A)]
        cnt[-1]+=1
    assert cnt==[37,85,200,912,1653,1205,3047,7813] and bad
    assert [dims[j]for j in caps]==list(caps.values())
    assert all(firstW)
    print('Independent original full census',cnt,', exact first-19 ranks',[dims[j]for j in caps],flush=True)
    print('Separated ordinary size-nine failure:',bad[0],str(bad[1]),float(Q(str(bad[1]))),flush=True)
    print('First exact nonzero V7 W_j reads:',[(a,float(Q(str(b))))for a,b in firstW],flush=True)
    return firstW

if __name__=='__main__':check(tableau())
