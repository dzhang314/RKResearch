"""Bind the three real adjoints to literal original stages (also outward)."""
from certify import *
from functools import lru_cache
from hole import shape,catalog,size,rows,weights,T4,T5,T6

def dot0(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def sign(x):return x.sign() if isinstance(x,I) else (1 if x>0 else -1 if x<0 else 0)
def mid(x):return (x.lo+x.hi)/2 if isinstance(x,I) else x
def contains0(x):return x.lo<=0<=x.hi if isinstance(x,I) else abs(x)<mp.mpf('1e-60')
def choose(x):
    if isinstance(x,I):return min(abs(x.lo),abs(x.hi)) if x.sign() else 0
    return abs(x) if abs(x)>mp.mpf('1e-65') else 0
def solve_rect(M,b,n):
    rows=[list(a)+[v]for a,v in zip(M,b,strict=True)]
    w0=len(M[0]);piv=[];js=[];j0=0
    for j in range(w0):
        i=max(range(j0,len(rows)),key=lambda i:choose(rows[i][j]))
        x=rows[i][j]
        if not choose(x):continue
        piv.append(x);js.append(j)
        rows[i],rows[j0]=rows[j0],rows[i]
        rows[j0]=[a/x for a in rows[j0]]
        for k in range(j0+1,len(rows)):
            v=rows[k][j]
            if type(v) is int and not v:continue
            rows[k]=[a-v*b for a,b in zip(rows[k],rows[j0],strict=True)]
        j0+=1
        if j0==n:break
    assert len(js)==n,('actual pivot rank failure',len(js),n)
    r=[0]*w0
    for m in range(n-1,-1,-1):
        j=js[m];r[j]=rows[m][-1]-sum(rows[m][k]*r[k]for k in js[m+1:])
    return r,piv
def out(A,w):
    return [sum(w[i]*A[i][j]for i in range(j+1,len(A)))for j in range(len(A))]
def plusrow(A,i,d,z):
    A[i]=[a+z*b for a,b in zip(A[i],d[:i],strict=True)]
def stepadd(A,i,d,z):
    plusrow(A,i,list(d)+[0]*max(0,i-len(d)),z)

def physical(data,C,quiet=False):
    x,y,e,d0,d1,d2,u,v,a,b,t,P2,P3,P4,M,rho,K,G,L1,W=[data[k]for k in (
        'x','y','e','d0','d1','d2','u','v','a','b','t','P2','P3','P4','M','rho','K','G','L1','W')]
    J4=[C(QF(z))for z in ['1/66','-3/11','14/11','-2','1']]
    H=[0]+J4
    q0,qe=C(QF(1,42)),C(QF(64,525))
    N=mul(nod([x,y,d0,d1,d2,u]),P4);Np=deriv(N)
    L3=xy(mul([-y,1],L1),rho)
    B0=q0-ev(L3,0)/(ev(deriv(H),0)*ev(N,0))
    qy=ev(W,y)/ev(deriv(mul([-e,1],H)),y)
    By=qy/(1-y)-ev(deriv(L3),y)/(ev(deriv(H),y)*ev(Np,y))
    Be=qe/(1-e)
    bw=lambda q:-ev(L3,q)/(ev(H,q)*ev(Np,q))
    c=[C(0)]*7+[x,y,d0,e,d1,d2,u,v,u,a,b,t]
    B=[B0]+[C(0)]*6+[bw(x),By,bw(d0),Be,bw(d1),bw(d2),bw(u)*2/3,bw(v),bw(u)/3,bw(a),bw(b),bw(t)]
    P=[w*(1-z)for w,z in zip(B,c,strict=True)]
    ix=[0,7,8,9,11,12,13,14,16,17,18]
    assert all(sign(P[i])for i in ix)
    assert sign(P[15])and sign(P[10])and sign(By)
    nu=[C(0)]*19
    for i in ix:nu[i]=1/prod(c[i]-c[j]for j in ix if j!=i)
    T1=lambda u:(1-u)/2
    T=[T1,lambda z:T1(z)*B1(z),lambda z:T1(z)*B2(z)]
    ks=xy(K,rho);gs=xy(G,rho)
    sig=-ev(ks,t);S0=[z*sig for z in nu]
    high=lambda more,pn:[z*ev(pn,c[i])if i in more else C(0)for i,z in enumerate(nu)]
    d9=high(ix[:-1],[-t,1])
    d8=high(ix[:-2],P2)
    d7=high(ix[:-3],P3)
    q=[C(0)]*19;r=[C(0)]*19
    for i in (17,18):q[i]=data['lam']/(nu[i]*ev(deriv(P2),c[i]))
    for i in (16,17,18):r[i]=data['mu']/(nu[i]*ev(deriv(P3),c[i]))
    tau=[z/(nu[14]*ev(P3,v))for z in d7[:15]]
    eps=rho*data['delta']*nu[14]*ev(P3,v)/P[15];assert sign(eps)
    r[15]=eps/(nu[14]*ev(P3,v))
    PP=[[p*z**j for p,z in zip(P,c,strict=True)]for j in range(3)]
    cc=[dot0(w,q)for w in PP];kk=[dot0(w,r)for w in PP]
    G1=cc[0];R0=kk[0]
    assert contains0(G1-rho*data['g'])and contains0(R0-rho),(G1,rho*data['g'],R0,rho)
    tL=add(ks,[sig])
    Sq=[tL,
        add(add(xy(tL,t),xy(P2,cc[1])),add(add(xy(P3,kk[1]),xy(mul([C(QF(1,3)),C(QF(2,3))],gs),-1)),xy(P4,2*R0/3))),
        add(add(xy(tL,t*t),xy(P2,cc[2])),add(add(xy(P3,kk[2]),xy(mul([C(QF(1,6)),C(QF(1,3)),C(QF(1,2))],gs),-1)),
            mul(P4,[G1/2+R0*(C(QF(1,3))+v/2),R0/2])))]
    Sq[0]=[sig]
    assert all(contains0(z)for j in (1,2)for z in Sq[j][j+1:])
    Sq=[z[:j+1]for j,z in enumerate(Sq)]
    S=[[w*ev(z,q0)for w,q0 in zip(nu,c,strict=True)]for z in Sq]
    ans=[[p*fg(z)+h for p,z,h in zip(P,c,rv,strict=True)]for fg,rv in zip(T,S,strict=True)]
    # Real early original stage rows, not a factorized profile substitute.
    A0=[[C(QF(a)/2)for a in row.split()]for row in rows]
    B6=[C(QF(a)/2)for a in weights.split()]
    for k in range(7):c[k]=sum(A0[k],C(0))
    early=shape(A0,T6)
    A0.append(solve_rect([early[t]for t in T4],[x**size(t)/size(t)for t in T4],6)[0])
    Q5=shape(A0,T5)
    A0.append(solve_rect(list(Q5.values()),[y**size(t)/size(t)for t in T5],8)[0])
    X5=list(shape(A0,T5).values())
    eta=[(dot0(A0[7],early[t])-x**size(t)/size(t))/ev(H,x)for t in T5]
    base=[solve_rect(X5,[C(QF(1,j))if size(t)==j else C(0)for t in T5],9)[0]for j in range(1,6)]
    base.append(solve_rect(X5,eta,9)[0])
    def brow(z):return [sum(a*z**(j+1)for j,a in enumerate(v[:5]))+v[5]*ev(H,z)for v in zip(*base,strict=True)]
    for i in range(9,19):
        w=B6+[C(0)]*(i-7)if i==10 else brow(c[i])+[C(0)]*(i-9)
        if i==15:w=[*A0[13],C(0),C(0)]
        A0.append(w)
    A=[list(r)for r in A0]
    stepadd(A,15,tau,eps)
    stepadd(A,18,d9,ks[1]/P[18])
    for i in (16,17,18):
        stepadd(A,i,d8,q[i]);stepadd(A,i,d7,r[i])
    # Receive the true repeated-clock contrast in the last three stages.
    con=[C(0)]*16;con[13]=-C(1);con[15]=C(1)
    rho8=nod([c[i]for i in ix[:-3]])
    moms=[sum(w[i]*ev(rho8,c[i])for i in (16,17,18))for w in
          [*PP,[p*z**3 for p,z in zip(P,c,strict=True)]]]
    zv=[ans[j][15]-out(A,PP[j])[15]for j in (0,1)]
    amp,pivR=solve_rect([moms[:2],moms[1:3]],zv,2)
    assert any(sign(z)for z in amp)
    for i in (16,17,18):stepadd(A,i,con,ev(amp,c[i])*ev(rho8,c[i]))
    assert all(contains0(out(A,w)[15]-ans[j][15])for j,w in enumerate(PP[:2]))
    ans2=out(A,PP[2])[15]
    chi=ans2-ans[2][15]
    ans[2][15]=ans2;ans[2][13]-=chi
    S[2][15]+=chi;S[2][13]-=chi
    # Low donors after moving the actual honest e between d0 and d1.
    V5=list(shape(A0,T5).values());V6=list(shape(A0,T6).values())
    allpiv=[pivR]
    for i in (13,12,11,10,9):
        BB,nn=(V6,12)if i>=12 else (V5,9)
        unit,pp0=solve_rect([g[:nn]for g in BB],[-g[i]for g in BB],nn)
        tap=unit+[C(0)]*(i-nn)+[C(1)]
        assert all(contains0(dot0(tap,f[:i+1]))for f in BB)
        L=nod([c[k]for k in ix if k<=i])
        iz=[k for k in range(i+1,19)if k in ix or k==15]  # equal-c receiver copied physically
        mm=[sum(P[k]*c[k]**j*ev(L,c[k])for k in iz)for j in range(5)]
        v=[ans[j][i]-out(A,PP[j])[i]for j in range(3)]
        n=1 if i==13 else 2 if i>=11 else 3
        M0=[mm[j:j+n]for j in range(3)]
        sol,piv=solve_rect(M0[:n],v[:n],n)
        for k in iz:stepadd(A,k,tap,ev(sol,c[k])*ev(L,c[k]))
        assert all(contains0(out(A,PP[j])[i]-ans[j][i])for j in range(3)),('real donor',i)
        allpiv.extend([pp0,piv])
    assert all(contains0(w-z)for v,w0 in zip(ans,PP,strict=True)for w,z in zip(v,out(A,w0),strict=True))
    assert all(contains0(sum(A[i],C(0))-c[i])for i in range(19))
    # Difference from the earlier u is exactly the original strict tau_v.
    for k in range(15):
        o=A[13][k]if k<13 else C(0)
        assert contains0(A[15][k]-o-eps*tau[k])
    assert sign(A[15][14])and any(sign(A[i][15])for i in (16,17,18))
    T7=catalog(7);T8=catalog(8)
    f7=list(shape(A[:14],T7).values())
    f8=shape(A[:15],T8)
    _,p7=solve_rect(f7,[C(0)]*len(f7),14)
    _,p8=solve_rect(list(f8.values()),[C(0)]*len(f8),15)
    assert all(contains0(dot0(tau,w))for z,w in f8.items()if size(z)<=7)
    assert any(choose(dot0(tau,w))for z,w in f8.items()if size(z)==8)
    allpiv.extend([p7,p8])
    A.append([(p-b)/q0 for p,b in zip(P,out(A,B),strict=True)])
    c.append(C(1));B.append(q0);P.append(C(0))
    for row in S:row.append(C(0))
    assert all(contains0(v-w)for v,w in zip(out(A,B),P,strict=True))
    if not quiet:
        print("Physical e/twin live weights",[float(mid(P[i]))for i in (10,13,15,14)],"true reverse rank pivot floor",
               min(abs(float(mid(p)))for ps in allpiv for p in ps),flush=True)
        print("Nonzero actual post-v tap",float(mid(eps)),"actual rough contrast moments/pivots",[float(mid(z))for z in pivR],flush=True)
    return A,c,B,P,S
@lru_cache(None)
def n(t):return 1+sum(map(n,t))
def graft(t):
    yield tuple(sorted(t+((),)))
    for i,u in enumerate(t):
        for v in graft(u):yield tuple(sorted(t[:i]+(v,)+t[i+1:]))
def families(m):
    r=[()]
    for j in range(m):
        yield from r
        if j+1<m:r=sorted({d for t in r for d in graft(t)})
def replay(z,C):
    A,c,B,P,S=z
    U={};cnt=[0]*7;badp=None;badb=None;count=[0]*13;bad=[0]*13;twin9=None
    for t in families(12):
        k=n(t)
        flat=all(n(u)<=5 for u in t)
        count[k]+=1
        f=[prod(U[u][i]for u in t)for i in range(20)]
        for j in range(3):
            if k<=10-j:assert contains0(dot0(S[j],f));cnt[j]+=1
        pm=dot0(P,f)-C(QF(1,k*(k+1)))
        bm=dot0(B,f)-C(QF(1,k))
        if k<=9:assert contains0(pm);cnt[3]+=1
        if k<=10:assert contains0(bm);cnt[4]+=1
        if k<=8:assert contains0(f[13]-f[15])
        if k==9 and choose(f[13]-f[15])and twin9 is None:twin9=t
        if not contains0(bm):bad[k]+=1
        if flat and k<=11:assert contains0(pm);cnt[5]+=1
        if flat:assert contains0(bm);cnt[6]+=1
        if k==10 and not contains0(pm)and badp is None:badp=t,pm
        if k==11 and not contains0(bm)and badb is None:badb=t,bm
        if k<=11:U[t]=[k*dot0(r,f[:i])for i,r in enumerate(A)]
    assert cnt==[1205,486,200,486,1205,572,913]
    assert sum(count)==7813 and twin9 and badp and badb
    if C is I.box:
        assert -QF(6,10**7)<badp[1].lo<=badp[1].hi<-QF(59,10**8)
        assert QF(59,10**8)<badb[1].lo<=badb[1].hi<QF(6,10**7)
    print('Independent original leaf-graft',cnt,'ordinary all-size-12 census',sum(count),
          'separated size11/12',bad[11:13],flush=True)
    if badp:print('Separated p10 witness:',badp[0],float(mid(badp[1])),flush=True)
    if badb:print('Separated ordinary 11 witness:',badb[0],float(mid(badb[1])),flush=True)
    return badp,badb

if __name__=='__main__':
    if '--outward'in sys.argv:
        p=contract()
        z=physical(p,I.box)
        if '--all'in sys.argv:replay(z,I.box)
    else:
        mp.mp.dps=95
        p=core([mp.mpf(v)for v in CENT],environment(fq_m),True)
        z=physical(p,fq_m)
        replay(z,fq_m)
