"""Actual shifted-e degree-seven literal, five projected adjoints, and original carrier ranks."""
from gate7 import *
from physical import solve_rect,contains0,out,families,n
from hole import X,U,V,J,co,shape,catalog,rows,weights,T4,T5,T6,size,Q,P,wm
from scalar import bracket,ibro
from math import prod
def build():
    p=verify();x,y,e,d0,d1,J4,H,RR=[p[s]for s in ('x','y','e','d0','d1','J','H','R')]
    z=I(0);o=I(1);eps=I(QF(1,10**20))
    HH=P(X*sum(Q(str(v))*X**j for j,v in enumerate(J6)))
    ell=lambda a:sum(v/Q((j+1)*(j+2))for j,v in enumerate(co(a)))
    assert all(not ell(HH*P(X**j))for j in range(6))
    b20=I(QF(str(sum(v/Q(j+1)for j,v in enumerate(co(HH)))/HH.eval(1))))
    W=[I(QF(str(v)))for v in co(wm(HH,ell))]
    q0=ev(W,z)/ev(deriv(H),z);qe=ev(W,e)/ev(deriv(H),e)
    box=[(6,7),(20,21),(39,40),(60,61),(79,80),(93,94)]
    jr0=[bracket(J6,QF(l,100),QF(h,100),250)for l,h in box]
    jr=[r for i,r in enumerate(jr0)if i!=3]
    rr=[z,e,*jr]
    refp=[ev(W,r)/ev(deriv(H),r)for r in rr]
    assert all(q.sign()==1 for q in refp)
    rb=[u/(1-v)for u,v in zip(refp,rr,strict=True)]+[b20]
    bnodes=[*rr,o]
    lh=co(HH)
    extra=-sum(QF(str(u))/((k+7)*(k+8))for k,u in enumerate(lh))
    assert extra
    effect=sum(u*v**13 for u,v in zip(refp,rr,strict=True))-I(QF(1,14*15))
    assert contains0(effect-I(extra))and effect.sign()
    # Five non-e reference residues set the five new ordinary sites.
    free=list(map(I,[QF(1,3),QF(2,3)]))
    N6=nod([x,y,d0,d1,*free])
    J5,rem=pdiv(J4,[-e,1]);assert all(contains0(a)for a in rem)
    U4=[z]*5
    for j,r in enumerate(jr):
        u=(1-r)/(ev(N6,r)*ev(W,r)*ev(deriv(J5),r))
        U4=add(U4,xy(nod([s for i,s in enumerate(jr)if i!=j]),u))
    P5=add(J5,xy(U4,eps));N=mul([-e,1],mul(N6,P5))
    tails=[ibro(P5,QF(a,100),QF(b,100),145)for i,(a,b) in enumerate(box)if i!=3]
    s0=[z,o,x,y,e,d0,d1,*tails,*free,*jr]
    assert all((r-s).sign()for i,s in enumerate(s0)for r in s0[:i])
    L=[-e*eps,eps]
    b0=q0-ev(L,z)/(ev(deriv(H),z)*ev(N,z))
    be=qe/(1-e)-eps/(ev(deriv(H),e)*ev(deriv(N),e))
    ow=lambda a:-ev(L,a)/(ev(H,a)*ev(deriv(N),a))
    # Construct actual original stage rows and their original profiles.
    A=[[I(QF(v))*e for v in rr.split()]for rr in rows]
    B6=[I(QF(w))*e for w in weights.split()]
    F6=shape(A,T6)
    assert all(contains0(dot(B6,v)-e**size(t)/size(t))for t,v in F6.items())
    A.append(solve_rect([F6[t]for t in T4],[x**size(t)/size(t)for t in T4],6)[0])
    eta=[(dot(A[7],F6[t])-x**size(t)/size(t))/ev(H,x)for t in T5]
    G5=shape(A,T5)
    A.append(solve_rect(list(G5.values()),[y**size(t)/size(t)+w*ev(H,y)for t,w in zip(T5,eta,strict=True)],8)[0])
    assert A[8][7].sign()and any(r.sign()for r in eta)
    orig5=list(shape(A,T5).values());dec=[]
    for j in range(1,6):
        dec.append(solve_rect(orig5,[I(QF(1,j))if size(t)==j else z for t in T5],9)[0])
    dec.append(solve_rect(orig5,eta,9)[0])
    plain=lambda r:[sum(u*r**(i+1)for i,u in enumerate(v[:5]))+v[5]*ev(H,r)for v in zip(*dec,strict=True)]
    assert all(contains0(u-v)for u,v in zip(plain(e),B6+[z,z],strict=True))
    A.append(B6+[z,z])
    for r in (d0,d1):A.append(plain(r)+[z]*(len(A)-9))
    G6=shape(A,T6);G5=list(shape(A,T5).values())
    _,pi=solve_rect(list(G6.values()),[z]*len(G6),12)
    taps=[]
    for j in (9,10,11):
        t=solve_rect(orig5,[-f[j]for f in G5],9)[0]+[z]*(j-9)+[o]
        assert all(contains0(dot(t,f[:j+1]))for f in G5)
        assert any(dot(t,f[:j+1]).sign()for f in G6.values())
        taps.append(t)
    def receiver(r,i):
        a=plain(r)+[z]*(i-9)
        for k,(p,t)in enumerate(zip(RR,taps,strict=True),start=9):
            if k>=i:assert contains0(ev(p,r));continue
            a=[u+ev(p,r)*w for u,w in zip(a,t+[z]*(i-len(t)),strict=True)]
        return a
    A[10]=receiver(d0,10);A[11]=receiver(d1,11)
    for r in [*free,*tails]:A.append(receiver(r,len(A)))
    assert len(A)==19
    R6=shape(A[:12],T6)
    for r in rr[1:]:
        seat=receiver(r,12)
        assert all(contains0(dot(seat,w)-r**size(t)/size(t))for t,w in R6.items())
    print('Actual e is the identical polynomial decoder row; actual first12 V6 rank and all 6×37 virtual B6 inputs:',222,flush=True)
    c=[sum(u,z)for u in A[:7]]+[x,y,e,d0,d1,*free,*tails]
    b=[b0]+[z]*6+[ow(x),ow(y),be,ow(d0),ow(d1),*[ow(r)for r in [*free,*tails]]]
    p=[u*(1-r)for u,r in zip(b,c,strict=True)]
    ix=[0,*range(7,19)]
    assert all(v.sign()for i,v in enumerate(b)if i in ix)
    nu=[o/prod(c[i]-c[j]for j in ix if j!=i)if i in ix else z for i in range(19)]
    nv=[v*r for v,r in zip(nu,c,strict=True)]
    assert nu[9].sign()and nv[9].sign()and p[9].sign()
    A.append([(u-v)/b20 for u,v in zip(p,out(A,b),strict=True)])
    b.append(b20);p.append(z);c.append(o);nu.append(z);nv.append(z)
    assert all(contains0(v-sum(r,z))for v,r in zip(c,A,strict=True))
    assert all(contains0(u-v)for u,v in zip(p,out(A,b),strict=True))
    for j in range(16):
        lhs=dot(b,[r**j for r in c]);rhs=dot(rb,[r**j for r in bnodes])
        assert contains0(lhs-rhs)
        if j<=13:assert contains0(lhs-I(QF(1,j+1)))
    h=[ev(H,r)if i in ix else z for i,r in enumerate(c)]
    for va in [b,[w*r for w,r in zip(b,c,strict=True)],p]:
        assert contains0(dot(va,[u*u for u in h]))
    F6=shape(A,T6)
    for t,v in F6.items():
        if size(t)==6:
            assert contains0(sum(w*a*dot(row,v[:i])for i,(w,a,row)in enumerate(zip(b,h,A,strict=True))))
    for j in range(5):
        Qj=out(A,[w*r**j for w,r in zip(p,c,strict=True)])
        t0=lambda c:(1-c)*sum((k+1)*c**k for k in range(j+1))/((j+1)*(j+2))
        w=[v-w*t0(r)for v,w,r in zip(Qj,p,c,strict=True)]
        assert all(contains0(dot(w,g))for g in F6.values())
    print('Extra degree-thirteen p reference discrepancy from continuous:',str(extra),effect.show(),flush=True)
    print('Actual b reference through degree15, both H-square payouts, real 6+5 mixed terms, all five V6-projected adjoints; genuine carrier mass at e.',flush=True)
    return A,c,b,p,nu,nv
def replay(fixture):
    A,c,b,p,nu,nv=fixture
    D={};U={};ct=[0]*5;all0=0;fail=None;dropped=None
    for t in families(12):
        k=n(t);flat=all(n(u)<=5 for u in t)
        v=[prod((U[u][i]for u in t),start=I(1))for i in range(20)]
        if k<=10:
            assert contains0(dot(nu,v));ct[0]+=1
            if dot(nv,v).sign()and dropped is None:dropped=t,dot(nv,v)
            D[t]=v
        if k<=11:U[t]=[k*dot(r,v[:i])for i,r in enumerate(A)]
        P=dot(p,v)-I(QF(1,k*(k+1)));B=dot(b,v)-I(QF(1,k))
        if k<=7:assert contains0(P);ct[1]+=1
        if k<=8:assert contains0(B);ct[2]+=1
        if flat and k<=11:assert contains0(P);ct[3]+=1
        if flat:assert contains0(B);ct[4]+=1
        if k==9 and B.sign()and fail is None:fail=t,B
        all0+=1
    assert ct==[1205,85,200,572,913]and all0==7813
    # Small original-profile pivot frame with independent degree10/11.
    def selection(t):
        if n(t)<=7 or all(not a for a in t):return True
        return n(t) in (9,10)and len([u for u in t if n(u)==5])==1 and all(n(u)<=1 or n(u)==5 for u in t)
    q=[v[:19]for t,v in D.items()if selection(t)]
    s,piv=solve_rect(q,[I(0)]*len(q),18)
    assert all(I.box(w).sign()for w in piv)
    print('Original V10 rank exactly18 with sole true V10 carrier:',ct,'census',all0,flush=True)
    assert dropped
    print('Separated size-ten failure of former affine numerator carrier',dropped[0],dropped[1].show(),flush=True)
    if fail:print('Separated ordinary size-nine diagnostic',fail[0],fail[1].show(),flush=True)
if __name__=='__main__':
    f=build()
    if '--all'in sys.argv:replay(f)
