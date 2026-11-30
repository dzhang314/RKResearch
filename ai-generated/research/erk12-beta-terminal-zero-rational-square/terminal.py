"""Exact unit endpoint remesh retaining the earlier rational square."""
from pathlib import Path
import sys
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'erk12-off-one-earlier-rational-square'))
from actual import *
from actual import build as old_build

def real_mesh(P):
    x,y,e,d0,d1,h,F=[P[k]for k in ('x','y','e','b','d1','h','F')]
    one,z=I(1),I(0);delta=I(DZ)
    W=[sum(h[i+j+1]/(j+1)for j in range(len(h)-1-i))for i in range(len(h)-1)]
    bw=lambda a:ev(W,a)/ev(deriv(h),a)
    Z0=nod([z,x,y,e,d0,d1]);Z=mul(Z0,[-one,one])
    rr=P['rr'];mean=sum(rr)/4;alpha=-delta/sum((a-mean)**2 for a in rr)
    R=[z]*4
    for j,a in enumerate(rr):
        n=nod([u for i,u in enumerate(rr)if i!=j])
        R=add(R,xy(n,alpha*(a-mean)*ev(F,a)**2/(bw(a)*ev(Z,a)*ev(n,a))))
    K=nod([*rr,I(-4),I(-2)])
    fmod=lambda h:(pdiv(h,F)[1]+[z,z])[:2]
    a,b=fmod(mul(h,h))
    dd=a*(a-b*F[1])+b*b*F[0]
    assert dd.sign()
    inv=[(a-b*F[1])/dd,-b/dd]
    L=fmod(mul(mul(Z,K),inv))
    T=fmod(add(mul(mul(Z,R),inv),[z]+L))
    assert L[1].sign()
    t=T[1]/L[1]
    alpha=T[0]-t*L[0]
    assert alpha.sign()
    Q=add(mul(K,[-t,one]),R)
    N=mul(Z,Q)
    NN=mul(Z0,Q)
    ends=[(98255,98259),(274006,274012),(304490,304497),(802098,802104),
          (959836,959843),(-3999951,-3999945),(-2000159,-2000153)]
    late=[ibro(Q,QF(l,10**6),QF(h,10**6),162)for l,h in ends]
    assert all(ev(deriv(Q),r).sign()for r in late)
    assert all(contains0(a)for a in fmod(add(N,xy(mul(h,h),-alpha))))
    nodes=[z,x,y,e,d0,d1,*late,one]
    m=[*nodes,*rr]
    assert all((a-b).sign()for i,a in enumerate(m)for b in m[:i])
    wR=[bw(a)for a in [z,e,*rr]]
    assert all(w.sign()==1 for w in wR)
    mu=lambda L:sum(q*ev(L,a)/ev(F,a)for a,q in zip([z,e,*rr],wR,strict=True))+delta*L[13]
    W0=[]
    for a in nodes:
        LL,_=pdiv(N,[-a,one])
        W0.append(ev(F,a)*mu(LL)/ev(deriv(N),a))
    b=W0[:1]+[z]*6+W0[1:]
    assert all(w.sign()for w in W0)
    for k in range(12):
        assert contains0(sum(w*a**k for w,a in zip(W0,nodes,strict=True))-I(QF(1,k+1)))
    hh=[ev(h,a)/ev(F,a)for a in nodes]
    for j in range(7):
        assert contains0(sum(w*H*a**j for w,H,a in zip(W0,hh,nodes,strict=True)))
    for j in range(2):
        assert contains0(sum(w*H**2*a**j for w,H,a in zip(W0,hh,nodes,strict=True)))
    print('Unit endpoint exact square-pay alpha, b20:',alpha.show(),b[-1].show(),flush=True)
    print('Seven guarded simple physical remesh clocks:',[a.show()for a in late],flush=True)
    return late,b,N,NN

def build_terminal(P):
    z,o=I(0),I(1)
    tail,B,N,NN=real_mesh(P)
    A0,c0,_,_=old_build(P)
    F=P['F']
    k0=[0,7,8,9,10,11,12,13,14]
    co=[[z]*9 for _ in range(12)]
    for i in k0:
        L=nod([c0[j]for j in k0 if j!=i]);L=xy(L,ev(F,c0[i])/ev(L,c0[i]))
        for j in range(min(i,12)):co[j]=add(co[j],xy(L,A0[i][j]))
    for i in [0,*range(7,20)]:
        assert all(contains0(ev(f,c0[i])/ev(F,c0[i])-(A0[i][j]if j<i else z))
                   for j,f in enumerate(co))
    row=lambda r:[ev(f,r)/ev(F,r)for f in co]
    A=[list(a)for a in A0[:12]]
    for r in tail:A.append(row(r)+[z]*(len(A)-12))
    c=c0[:12]+tail+[o]
    p=[w*(1-q)for w,q in zip(B,c,strict=True)]
    A.append([(u-v)/B[-1]for u,v in zip(p[:-1],out(A,B),strict=True)])
    assert all(len(a)==i for i,a in enumerate(A))
    assert all(contains0(sum(a,z)-r)for a,r in zip(A,c,strict=True))
    assert all(contains0(a-b)for a,b in zip(p,out(A,B),strict=True))
    nu=[ev(F,q)/ev(deriv(NN),q)if i in [0,*range(7,19)]else z for i,q in enumerate(c)]
    A1=row(o)+[z]*7
    return A,c,B,p,nu,A1

def census(T):
    A,c,b,p,nu,A1=T
    z,o=I(0),I(1)
    W=[]
    for j in range(5):
        Tj=lambda q:(1-q)*sum((i+1)*q**i for i in range(j+1))/((j+1)*(j+2))
        W.append([a-q*Tj(r)for a,q,r in zip(out(A,[u*r**j for u,r in zip(p,c,strict=True)]),p,c,strict=True)])
    U={};cnt=[0]*7;ranks=[]
    bad=None;sep=None
    for t in families(12):
        k=n(t)
        f=[prod((U[u][i]for u in t),start=o)for i in range(20)]
        if k<=6:
            assert all(contains0(dot(w,f))for w in W)
            assert contains0(dot([a-b for a,b in zip(A[-1],A1,strict=True)],f[:19]))
            cnt[0]+=1
        if k<=7:
            assert contains0(dot(p,f)-I(QF(1,k*(k+1))));cnt[1]+=1
        if k==7 and sep is None:
            x=dot([a-b for a,b in zip(A[-1],A1,strict=True)],f[:19])
            if x.sign():sep=t,x
        if k<=8:
            assert contains0(dot(b,f)-I(QF(1,k)));cnt[2]+=1
        if k==9 and bad is None:
            r=dot(b,f)-I(QF(1,k))
            if r.sign():bad=t,r
        if k<=10:
            assert contains0(dot(nu,f));cnt[3]+=1
        flat=all(n(u)<=6 for u in t)
        if flat and k<=11:assert contains0(dot(p,f)-I(QF(1,k*(k+1))));cnt[4]+=1
        if flat:assert contains0(dot(b,f)-I(QF(1,k)));cnt[5]+=1
        if k<=7 or (k<=11 and all(not a for a in t)):ranks.append(f[:19])
        if k<12:U[t]=[k*dot(a,f[:i])for i,a in enumerate(A)]
        cnt[-1]+=1
    assert cnt==[37,85,200,1205,912,1653,7813] and bad and sep
    _,pv=solve_rect(ranks,[z]*len(ranks),19)
    assert all(I.box(u).sign()for u in pv)
    print('True prefix V11 rank19, 5 V6 adjoints, p7/b8, V10 carrier, flat and full census:',cnt,flush=True)
    print('First actual V7 terminal deviation from nominal rational continuation:',sep[0],sep[1].show(),flush=True)
    print('Separated first size9 failure, not order9:',bad[0],bad[1].show(),flush=True)

if __name__=='__main__':
    PP=verify()
    TT=build_terminal(PP)
    census(TT)
