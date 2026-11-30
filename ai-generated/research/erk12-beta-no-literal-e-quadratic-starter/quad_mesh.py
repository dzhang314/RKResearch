"""Exact seven-reference quadratic-gauge remesh and all original rooted conditions."""
from quad_early import *
from physical import n,families,out
from math import prod


def mesh(P):
    h,F,refs=P['h'],P['F'],P['refs'];z,o=I(0),I(1); allref=[z,*refs]
    int1=lambda p:sum(a/(j+1)for j,a in enumerate(p))
    J=h[1:];Z=nod(P['clk']);eps=I(Q(1,10**12))
    def mass(a):
        L,r=pdiv(h,[-a,o]);assert all(contains0(t)for t in r)
        return int1(L)/ev(deriv(h),a)
    q=list(map(mass,allref));assert all(t.sign()==1 for t in q)
    for j in range(12):assert contains0(sum(a*t**j for a,t in zip(q,allref,strict=True))-Q(1,j+1))
    R=[z]*6;F_=lambda a:ev(F,a)
    for i,a in enumerate(refs):
        l=nod([b for j,b in enumerate(refs)if i!=j]);Dl=ev(l,a)
        assert Dl.sign() and ev(Z,a).sign() and F_(a).sign()
        co=F_(a)**2/(q[i+1]*ev(Z,a)*Dl**2)
        R=add(R,xy(l,co))
    E=[v/F[-1]for v in F[:2]]+[o]
    fm=lambda p:(pdiv(p,E)[1]+[z,z])[:2]
    a,b=fm(mul(h,h));ff=a*(a-E[1]*b)+E[0]*b*b
    assert ff.sign()
    ih=[(a-E[1]*b)/ff,-b/ff]
    M0=fm(mul(mul(Z,J),ih));T0=add([z]+J,xy(R,eps));M1=fm(mul(mul(Z,T0),ih))
    assert M0[1].sign()
    t=M1[1]/M0[1];ss=M1[0]-t*M0[0]
    assert ss.sign()
    L=add(T0,xy(J,-t));N=mul(Z,L)
    assert all(contains0(a)for a in fm(add(N,xy(mul(h,h),-ss))))
    midt=(t.lo+t.hi)/2
    print('Raw exact remesh center t, closed square factor:',t.show(),ss.show(),flush=True)
    r2=[ibro(L,Q(l,1000),Q(g,1000),164)for l,g in [(74,75),(234,235),(446,447),(667,668),(854,855),(971,972)]]
    t2=ibro(L,midt-Q(1,20000),midt+Q(1,20000),164)
    late=[t2,*r2]
    assert all(ev(deriv(L),c).sign()for c in late)
    live=P['clk'][:-1]+late+[o]
    assert len(live)==14
    proof_merge=live+refs+[I(P['e'])]
    assert all((a-b).sign()for i,a in enumerate(proof_merge)for b in proof_merge[:i])
    for j in range(6):
        r=sum(w*a**j*ev(N,a)/F_(a)**2 for a,w in zip(allref,q,strict=True))
        assert contains0(r) if j<5 else r.sign()
    mu=lambda f:sum(w*ev(f,a)/F_(a)for a,w in zip(allref,q,strict=True))
    assert contains0(mu(N))
    B=[]
    for a in live:
        p,r=pdiv(N,[-a,o]);assert all(contains0(v)for v in r)
        den=ev(deriv(N),a);assert den.sign()
        B.append(F_(a)*mu(p)/den)
    assert all(b.sign()for b in B)
    for j in range(12):assert contains0(sum(a**j*b for a,b in zip(live,B,strict=True))-Q(1,j+1))
    hs=[P['H'](a)for a in live]
    for j in range(8):assert contains0(sum(a**j*b*u for a,b,u in zip(live,B,hs,strict=True)))
    for j in range(3):assert contains0(sum(a**j*b*u**2 for a,b,u in zip(live,B,hs,strict=True)))
    print('Literal real 14-site mesh, all ordinary b live, seven simple complementary roots:',[a.show()for a in late],flush=True)
    return live,B,N,late


def tableau(P):
    z,o=I(0),I(1)
    A,back,_=physical(P);live,B,N,late=mesh(P)
    front=list(A)
    for t in late:
        A.append(back(t,front)+[z]*(len(A)-len(front)))
    c=[sum(row,z)for row in A[:7]]+live[1:]
    b=B[:1]+[z]*6+B[1:]
    p=[(1-a)*w for a,w in zip(c,b,strict=True)]
    assert b[-1].sign() and not p[-1].sign()
    A.append([(a-b)/B[-1]for a,b in zip(p[:-1],out(A,b),strict=True)])
    assert len(A)==20 and len(c)==20 and all(len(a)==i for i,a in enumerate(A))
    assert all(contains0(sum(a,z)-r)for a,r in zip(A,c,strict=True))
    assert all(contains0(a-b)for a,b in zip(p,out(A,b),strict=True))
    A0=back(o,front)+[z]*7
    G=shape(A,T6)
    for t in G:
        assert contains0(dot([a-b for a,b in zip(A[-1],A0,strict=True)],G[t][:-1]))
    return A,c,b,p,A0


def census(T):
    A,c,b,p,A0=T;z,o=I(0),I(1)
    W=[]
    for j in range(5):
        Tj=lambda q:(1-q)*sum((i+1)*q**i for i in range(j+1))/((j+1)*(j+2))
        W.append([a-w*Tj(r)for a,w,r in zip(out(A,[v*t**j for v,t in zip(p,c,strict=True)]),p,c,strict=True)])
    U={};counts=[0]*6;choose=[];bad=None;sep=None
    for t in families(12):
        k=n(t)
        g=[prod((U[a][i]for a in t),start=o)for i in range(20)]
        if k<=6:
            assert all(contains0(dot(w,g))for w in W);counts[0]+=1
        if k<=7:
            assert contains0(dot(p,g)-Q(1,k*(k+1)));counts[1]+=1
        if k<=8:
            assert contains0(dot(b,g)-Q(1,k));counts[2]+=1
        if k==9 and not bad:
            f=dot(b,g)-Q(1,k)
            if f.sign():bad=t,f
        if k==7 and not sep:
            d=dot([a-b for a,b in zip(A[-1],A0,strict=True)],g[:-1])
            if d.sign():sep=t,d
        vv=all(n(a)<=6 for a in t)
        if vv and k<=11:assert contains0(dot(p,g)-Q(1,k*(k+1)));counts[3]+=1
        if vv:assert contains0(dot(b,g)-Q(1,k));counts[4]+=1
        if k<=11:choose.append((t,g))
        if k<12:U[t]=[k*dot(a,g[:i])for i,a in enumerate(A)]
        counts[-1]+=1
    assert counts==[37,85,200,912,1653,7813]and bad and sep
    print('Original 7813; true projected V6, p7 and b8, pflat and bflat:',counts,flush=True)
    print('A separated true size-nine residual:',bad[0],bad[1].show(),'; not ordinary9.',flush=True)
    print('A true size-seven change of last row:',sep[0],sep[1].show(),flush=True)
    # All size<=9, plus degree-nine standard polynomial and the H*x^5
    # profile carried by a size-6 child with three leaves.
    def frame(t):return n(t)<=7 or all(not a for a in t) or \
        (sum(n(a)==1 for a in t)>=1 and len([a for a in t if a])==1)
    small=[g for t,g in choose if frame(t)]
    v10=[g[:-1]for t,g in choose if n(t)<=10 and frame(t)]
    _,piv=solve_rect(v10,[z]*len(v10),19)
    _,piv2=solve_rect(small,[z]*len(small),20)
    assert all(I.box(v).sign()for v in piv+piv2)
    print('Original prefix V10 rank19, full V11 rank20 and penultimate p nonzero:',p[-2].show(),flush=True)

if __name__=='__main__':
    P=regular(); T=tableau(P); census(T)
