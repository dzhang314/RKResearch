"""Exact real early compensation pair at y=99/100, checked with Arb."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-beta-onset-six-two-endpoint'))
from arith import *
from mesh import trees,n,out,Tg
from flint import arb,ctx,fmpq
from math import prod
ctx.prec=830
Y=Q(99,100)
ZERO=arb(0);ONE=arb(1)

def C(x):
    return arb(fmpq(x.numerator,x.denominator))if isinstance(x,Q)else arb(x)
def sign(x):
    return 1 if x>0 else (-1 if x<0 else 0)
def guard(x):
    assert sign(x)
    return x
def zero(x):return C(x).contains(0)
def rank_solve(u,r,w,verify=True):
    V=[list(map(C,a[:w]))+[C(b)]for a,b in zip(u,r,strict=True)]
    for j in range(w):
        ii=[i for i in range(j,len(V))if sign(V[i][j])]
        assert ii,('rank separation',j,w)
        i=max(ii,key=lambda i:abs(float(V[i][j].mid())))
        V[j],V[i]=V[i],V[j]
        p=guard(V[j][j]);V[j]=[a/p for a in V[j]]
        for i in range(j+1,len(V)):
            p=V[i][j]
            if p:V[i]=[a-p*b for a,b in zip(V[i],V[j],strict=True)]
    a=[ZERO]*w
    for j in reversed(range(w)):a[j]=V[j][-1]-dot(V[j][j+1:-1],a[j+1:])
    if verify:assert all(zero(dot(a,z[:w])-b)for z,b in zip(u,r,strict=True))
    return a

def orient(poly,lo,hi,num):
    f=lambda z:ev(poly,C(z)); x=sign(f(lo));assert x and sign(f(hi))==-x
    z=arb(C((lo+hi)/2),C((hi-lo)/2));assert sign(ev(deriv(poly),z))
    for j in range(num):
        m=(lo+hi)/2;v=sign(f(m))
        if not v:break
        if v==x:lo=m
        else:hi=m
    assert sign(f(lo))*sign(f(hi))==-1
    assert hi-lo<Q(1,2**(num-15))
    return arb(C((lo+hi)/2),C((hi-lo)/2))

def poles():
    def jac(k):
        M=[[Q(1,i+j+2)for j in range(k)]for i in range(k)]
        a,p=exact_solve(M,[-Q(1,k+j+2)for j in range(k)],k)
        assert all(p)
        return a+[Q(1)]
    W,V=jac(5),jac(6)
    L=add(V,xy(W,-ev(V,Y)/ev(W,Y)))
    J,rr=pdiv(L,[-Y,Q(1)]);assert not any(rr)
    K=[Q(0)]+J
    gamma=sum(v/(j+1)for j,v in enumerate(K))
    assert gamma and all(sum(v/(j+i+1)for j,v in enumerate(K))==gamma*Y**i for i in range(6))
    e=orient(list(map(C,J)),Q(4935,10000),Q(4936,10000),290);x=e/2
    y=C(Y);M=nod([ZERO,ZERO,e,e]);N=mul(M,[ZERO,-e,ONE])
    P=add(xy(M,ev(deriv(N),y)),xy(N,-ev(deriv(M),y)))
    K1=list(map(C,K))
    F=add(xy(P,ev(K1,x)),xy(K1,-ev(P,x)))
    d=orient(F,Q(6997,10000),Q(6999,10000),225)
    assert sign(ev(deriv(P),d)) and all(sign(ev(K1,a))for a in (x,y,d))
    print('Exact real nested root at e,d:',str(e),str(d),flush=True)
    print('Exact off-1 ordinary leakage moment payout γ=',gamma,flush=True)
    return e,x,y,d,K1,C(gamma)

def apply(a,b):return dot(a,b[:len(a)])

def front(P):
    e,x,y,d,K,gamma=P
    r=[[C(Q(v))*e for v in z.split()]for z in rows]
    b=[C(Q(v))*e for v in weights.split()]
    assert all(zero(apply(b,v)-e**size(t)/size(t))for t,v in shape(r,T6).items())
    r.append(b)
    for c in (x,y):
        S=shape(r,T5)
        r.append(rank_solve(list(S.values()),[c**size(t)/size(t)for t in S],len(r)))
    S=shape(r,T6)
    alpha={t:(x**size(t)/size(t)-apply(r[8],v))/ev(K,x)for t,v in S.items()}
    R=lambda t,c:c**size(t)/size(t)-alpha[t]*ev(K,c)
    eta={t:apply(r[9],v)-R(t,y)for t,v in S.items()}
    assert all(zero(alpha[t]) and zero(eta[t])for t in T5)
    assert any(sign(a[0]*b[1]-a[1]*b[0])for a in zip(alpha.values(),eta.values())for b in zip(alpha.values(),eta.values()))
    r.append(rank_solve(list(S.values()),[R(t,d)for t in S],10))
    S=shape(r,T6)
    rank_solve(list(S.values()),[ZERO]*len(S),11,False)
    def response(c,extras=None):
        g=lambda t: ZERO if extras is None else extras[t]
        return rank_solve(list(S.values()),[R(t,c)+g(t)for t in S],11)
    return r,response,alpha,eta

def trim(P,x):
    a=list(reversed(P));m=len(a)-1
    for i in range(m):a[i+1]+=a[i]*x
    assert zero(a[-1])
    return list(reversed(a[:m]))

def make(P,v0=Q(1,36)):
    e,x,y,d,K,gamma=P
    A,response,alpha,eta=front(P)
    clocks=[sum(z,ZERO)for z in A]
    tail=list(map(C,map(Q,['-1/2','-1/4','5/4','3/2','1/10','2/5','4/5'])))
    site=[ZERO,e,x,y,d,*tail,ONE];assert len(site)==13
    N=nod(site);l=[trim(N,a)for a in site]
    assert all(sign(a-b)for i,a in enumerate(site)for b in site[:i])
    integ=lambda a:sum(v/(j+1)for j,v in enumerate(a))
    nu=C(v0)*ev(deriv(N),y)-integ(l[3])
    w=[(integ(z)+nu)/guard(ev(deriv(N),a))for a,z in zip(site,l,strict=True)]
    assert all(sign(v)for v in w) and zero(w[3]-C(v0)) and sign(nu)
    s1=s2=w[3]/2
    beta={t:(gamma*alpha[t]-s1*eta[t])/s2 for t in alpha}
    assert any(sign(eta[t]*beta[u]-eta[u]*beta[t])for t in eta for u in eta)
    A.append(response(y,beta));clocks.append(y)
    for a in tail:
        A.append(response(a)+[ZERO]*(len(A)-11));clocks.append(a)
    clocks.append(ONE)
    b=w[:1]+[ZERO]*6+w[1:3]+[s1,w[4],s2,*w[5:]]
    assert len(A)==19 and len(b)==len(clocks)==20
    assert all(zero(dot(b,[a**j for a in clocks])-C(Q(1,j+1)))for j in range(12))
    p=[w*(1-a)for w,a in zip(b,clocks,strict=True)]
    assert sign(p[9]) and sign(p[11])
    u=out(A,b[:-1]);A.append([(a-v)/b[-1]for a,v in zip(p[:-1],u,strict=True)])
    assert len(A)==20 and all(len(r)==i and zero(sum(r,ZERO)-a)for i,(r,a) in enumerate(zip(A,clocks,strict=True)))
    assert all(zero(a-v)for a,v in zip(out(A,b),p,strict=True))
    V=shape(A,T6)
    assert all(zero(v[9]-v[11])for v in V.values())
    assert any(sign(apply(A[9],v)-apply(A[11],v))for v in V.values())
    for t,v in V.items():
        before=ONE/size(t)-alpha[t]*ev(K,ONE)
        assert zero(apply(A[-1],v)-before)
    nd=[0,7,8,10,*range(12,19)];n0=[ZERO]*20
    assert len(nd)==11
    for i in nd:n0[i]=1/prod(clocks[i]-clocks[j]for j in nd if j!=i)
    print('Two physical live off-1 twin weights and independent low anomalies; exact terminal pure read.',flush=True)
    return A,clocks,b,p,n0

def verify(B):
    A,c,b,p,H=B;U={};frame={}
    W=[[u-v*Tg(j,z)for u,v,z in zip(out(A,[w*s**j for w,s in zip(p,c,strict=True)]),p,c,strict=True)]
        for j in range(5)]
    first=None;ct=[0]*7
    for t in trees(12):
        m=n(t);V=[prod(U[s][i]for s in t)for i in range(20)]
        b0=dot(b,V)-C(Q(1,m));p0=dot(p,V)-C(Q(1,m*(m+1)))
        if m<=6:assert all(zero(dot(w,V))for w in W);ct[0]+=1
        if m<=7:assert zero(p0);ct[1]+=1
        if m<=8:assert zero(b0);ct[2]+=1
        if all(n(a)<=6 for a in t):
            if m<=11:assert zero(p0);ct[3]+=1
            assert zero(b0);ct[4]+=1
        if m<=10:assert zero(dot(H,V));ct[5]+=1
        if m==9 and first is None and sign(b0):first=t,b0
        if m<=11:U[t]=[m*apply(r,V)for r in A];frame[t]=V
        ct[6]+=1
    assert ct==[37,85,200,912,1653,1205,7813] and first
    for m,r in [(6,11),(7,15),(8,16),(9,17),(10,18),(11,19)]:
        V=[v for t,v in frame.items()if n(t)<=m]
        rank_solve(V,[ZERO]*len(V),r,False)
    print('Full original census',ct,'exact rank ladder 11,15,16,17,18,19. First ordinary-nine failure',first,flush=True)

if __name__=='__main__':verify(make(poles()))
