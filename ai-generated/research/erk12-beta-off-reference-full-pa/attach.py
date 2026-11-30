"""Actual full pA attachment for the fixed off-reference virtual-B6 starter."""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(here/'erk12-beta-off-reference-virtual-b6'))
from actual_early import *
from scalar_pa import step
from physical import stepadd
from fractions import Fraction as RF

def full():
    base=live()
    A,c,*_=base
    A=[list(a)for a in A[:12]];c=c[:12]
    z=I(0);o=I(1);e=c[9]
    x,y,d0,d1=c[7],c[8],c[10],c[11]
    ch=certify();d2,d3,mm,C4=step(ch);J4=ch['j'];H=ch['h']
    t0=[I(RF(v))for v in ['2/25','31/100','43/100','17/25','91/100']]
    aa=[*c[:1],*c[7:],d2,d3,*t0,o]
    assert all((q-v).sign()for i,q in enumerate(aa)for v in aa[:i])
    assert all(ev(H,v).sign()for v in [x,y,d0,d1,d2,d3,*t0])
    P5=nod(t0);N=mul(nod([x,y]),mul(C4,P5))
    assert len(N)==12
    fk=mul(P5,mm);K2=mm[1]
    Ku=ev(fk,o)/ev(J4,o)
    Kj=(ev(deriv(fk),o)-Ku*ev(deriv(J4),o))/ev(J4,o)
    K=[Ku-Kj+K2,Kj-2*K2,K2]
    ll,rr=pdiv(xy(add(fk,xy(mul(K,J4),-1)),2),[o,-2*o,o])
    assert all(contains0(u)for u in rr+ll[4:])
    L3=ll[:4]
    q0=I(RF(1,42));qe=I(RF(64,525))
    b0=q0-ev(L3,z)/(ev(deriv(H),z)*ev(N,z))
    V5=shape(A,T5);M5=list(V5.values())
    d=[(dot(A[7],v[:7])-x**size(t)/size(t))/ev(H,x)for t,v in V5.items()]
    M=[v[:9]for v in M5]
    V=[solve_rect(M,[I(RF(1,j))if size(t)==j else z for t in T5],9)[0]for j in range(1,6)]
    V.append(solve_rect(M,d,9)[0])
    oldtau=[solve_rect(M,[-w[i]for w in M5],9)[0]+[z]*(i-9)+[o]for i in (9,10,11)]
    for u in (d2,d3,*t0):
        a=[sum(u**(j+1)*w for j,w in enumerate(v[:5]))+v[5]*ev(H,u)for v in zip(*V,strict=True)]
        A.append(a+[z]*(len(A)-9));c.append(u)
        for w,tap in zip(ch['R'],oldtau,strict=True):stepadd(A,len(A)-1,tap,ev(w,u))
    V6=list(shape(A,T6).values())
    ts=[]
    for j in (12,13):
        a,pi=solve_rect([w[:12]for w in V6],[-w[j]for w in V6],12)
        assert all(I.box(v).sign()for v in pi)
        tau=a+[z]*(j-12)+[o]
        assert all(contains0(dot(tau,v[:j+1]))for v in V6)
        ts.append(tau)
    ix=[0,7,8,*range(10,19)]
    w=lambda j,I:prod(c[j]-c[i]for i in I if i!=j)
    nu=[o/w(j,ix)if j in ix else z for j in range(19)]
    nv=[u*v for u,v in zip(nu,c,strict=True)]
    bp=lambda v:-ev(L3,v)/(ev(H,v)*ev(deriv(N),v))
    b=[b0]+[z]*6+[bp(x),bp(y),qe/(1-e),*[bp(v)for v in c[10:]]]
    p=[u*(1-v)for u,v in zip(b,c,strict=True)]
    assert all(p[i].sign()for i in [*ix,9])
    t=c[-1];sig=lambda v:-ev(K,t)+(v-t)/7
    S=[n*sig(a)for n,a in zip(nu,c,strict=True)]
    Target=[s+a*(1-v)/2 for s,a,v in zip(S,p,c,strict=True)]
    dar=[(ev(K,c[i])+sig(c[i]))/(p[-1]*(c[i]-t)*w(i,ix[:-1]))if i in ix[:-1]else z for i in range(18)]
    stepadd(A,18,dar,o)
    for j,tau in reversed(list(zip((12,13),ts,strict=True))):
        rv=[prod(c[i]-c[k]for k in ix if k<=j)if i in ix and i>j else z for i in range(19)]
        mom=dot(p,rv);assert mom.sign()
        amp=(Target[j]-out(A,p)[j])/mom
        assert amp.sign()
        for i in range(j+1,19):stepadd(A,i,tau,amp*rv[i])
        print('True latest original donor with nonzero paid moment',j+1,mom.show(),flush=True)
    q=out(A,p)
    if not all(contains0(a-b)for a,b in zip(q,Target,strict=True)):
        raise AssertionError([(i,(a-b).show())for i,(a,b)in enumerate(zip(q,Target,strict=True))if not contains0(a-b)])
    assert all(contains0(sum(a,z)-v)for a,v in zip(A,c,strict=True))
    A.append([(u-v)/q0 for u,v in zip(p,out(A,b),strict=True)])
    b.append(q0);p.append(z);c.append(o);S.append(z);nu.append(z);nv.append(z)
    assert all(contains0(a-b)for a,b in zip(p,out(A,b),strict=True))
    V6=shape(A,T6)
    for j in range(5):
        Q0=out(A,[a*v**j for a,v in zip(p,c,strict=True)])
        Qj=[q-a*(1-v)*sum((k+1)*v**k for k in range(j+1))/((j+1)*(j+2))for q,a,v in zip(Q0,p,c,strict=True)]
        assert all(contains0(dot(Qj,v))for v in V6.values())
    print('All literal pA columns, paired true V6 source ranks, five projected adjoints preserved.',flush=True)
    return A,c,b,p,nu,nv,S

def braid(data):
    A,c,b,p,nu,nv,S=data
    U={};cnt=[0]*5;fail=None;all0=0
    for t in families(12):
        n0=n(t);flat=all(n(u)<=5 for u in t)
        v=[prod((U[u][i]for u in t),start=I(1))for i in range(20)]
        if n0<=10:
            assert all(contains0(dot(w,v))for w in (nu,nv,S))
            cnt[0]+=1
        if n0<=11:U[t]=[n0*dot(row,v[:i])for i,row in enumerate(A)]
        rv=dot(p,v)-I(RF(1,n0*(n0+1)));rb=dot(b,v)-I(RF(1,n0))
        if n0<=8:assert contains0(rv);cnt[1]+=1
        if n0<=9:assert contains0(rb);cnt[2]+=1
        if flat and n0<=11:assert contains0(rv);cnt[3]+=1
        if flat:assert contains0(rb);cnt[4]+=1
        if n0==10 and rb.sign()and fail is None:fail=t,rb
        all0+=1
    assert cnt==[1205,200,486,572,913]and all0==7813
    print('All original 7813 ordinary trees evaluated; proof-scope counts',cnt,flush=True)
    if fail:print('Separated actual size-ten ordinary failure',fail[0],fail[1].show(),flush=True)
if __name__=='__main__':
    z=full()
    if '--all'in sys.argv:braid(z)
