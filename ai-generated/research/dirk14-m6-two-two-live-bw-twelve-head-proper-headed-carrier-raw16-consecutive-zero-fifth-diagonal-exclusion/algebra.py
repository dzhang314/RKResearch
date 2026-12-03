"""Exact small-degree projections of the causal moment conditions."""
from scalar import *
from itertools import combinations,permutations
from math import gcd,prod
from functools import reduce

zero=C.constant(0); unit=C.constant(1)
def primitive(a):
    c=reduce(gcd,(abs(int(n)) for n in a.to_dict().values()),0)
    assert c
    h=ex(a,C.constant(c))
    d=h.to_dict()
    return -h if d[max(d)]<0 else h

def leadcoef(p,j,m):
    return C.from_dict({tuple(0 if i==j else int(z) for i,z in enumerate(ks)):val
        for ks,val in p.to_dict().items() if ks[j]==m})

def prem(f,p,j=0):
    n,d=int(p.degrees()[j]),int(f.degrees()[j])
    a=leadcoef(p,j,n); x=C.gens()[j]
    for m in range(d,n-1,-1):
        f=a*f-leadcoef(f,j,m)*x**(m-n)*p
        assert f.is_zero() or f.degrees()[j]<m
    return f

def res2(p,f,j):
    """Padded resultant with a genuine degree-two symbolic first polynomial."""
    assert p.degrees()[j]==2 and f.degrees()[j]>=2
    if not direct:return p.resultant(f,j)
    d=int(f.degrees()[j])
    a,b,c=[leadcoef(p,j,i) for i in (2,1,0)]
    rem=prem(f,p,j)
    r0,r1=[leadcoef(rem,j,i) for i in (0,1)]
    # The prem is a^(d-1) times the monic remainder over the fraction
    # field, so this quotient is the whole padded resultant over Z.
    return ex(a*r0*r0-b*r0*r1+c*r1*r1,a**(d-1))

def det(M):
    n=len(M)
    if direct:
        s=zero
        for js in permutations(range(n)):
            sign=(-1)**sum(js[i]>js[j] for i in range(n) for j in range(i+1,n))
            s+=sign*prod((M[i][j] for i,j in enumerate(js)),start=unit)
        return s
    dp={0:unit}
    for row in M:
        nd={}
        for use,p in dp.items():
            for j,b in enumerate(row):
                if use>>j&1:continue
                k=use|(1<<j)
                nd[k]=nd.get(k,zero)+(-1)**((use>>(j+1)).bit_count())*p*b
        dp=nd
    return dp[(1<<n)-1]

def build():
    p3,p4,L,D,G,Wf=main_identities()
    K,guard=quadratic()
    N=w*E(p4,u)-E(L,u)
    nodes=(Q(1),y,u); vals=(-E(L,1),-E(L,y),N)
    hx=hull((0,)+nodes); H=[]
    for n in range(6):
        q=ip(nodes,[a**(n+1)/b for a,b in zip(nodes,vals)])
        h=quo(su(mul(hull((0,)*(n+1)),D),mul(Wf,q)),hx)
        assert len(h)<=4
        H.append(h)
    d=one
    for h in H:
        for a in h:d=ex(d,d.gcd(a.b))*a.b
    guard*=mp(d)
    H=[sum(mp(a.a*ex(d,a.b),i) for i,a in enumerate(h)) for h in H]
    shared=reduce(lambda a,b:a.gcd(b),H)
    shared=shared.gcd(guard)
    H=[ex(h,shared) for h in H]
    assert all(h.degrees()==(3,6,15) for h in H)
    M=[(H[n+1],k*H[n+1],k*k*H[n+1],-k*H[n],-k*k*H[n]) for n,k in enumerate(range(2,7))]
    Dt=primitive(sat(det(M),guard))
    assert Dt.degrees()==(15,11,30)
    W0,dW0=cle(quo(Wf,hull((0,0))))
    W0=primitive(sat(W0,guard*dW0))
    assert W0.degrees()==(3,1,3)
    D5=primitive(ex(Dt,Z**4*W0**2))
    assert D5.degrees()==(5,9,24)
    p=primitive(sat(res2(K,D5,0),guard))
    assert p.degrees()==(0,7,21)
    return K,guard,H,M,D5,p,Wf,D

def curve1(J,K,D5,guard,Wf,D):
    def xcoeff(f,m):
        z=leadcoef(f,1,m)
        return B.from_dict({(int(i),0):int(c) for (_,j,i),c in z.to_dict().items()})
    def subst(f,q):
        r=Q()
        for j in range(int(f.degrees()[1]),-1,-1):r=r*q+Q(xcoeff(f,j))
        return r
    a,b=[xcoeff(J,i) for i in (1,0)]
    assert a.gcd(b).total_degree()==0
    q=-Q(b)/Q(a)
    k=[subst(zcoef(K,j),q) for j in range(3)]
    assert not E(k,x)
    V=-k[1]/k[2]-x
    val=E([subst(zcoef(D5,j),q) for j in range(6)],V)
    assert val
    def value(t):return subst(mp(t.a),q)/subst(mp(t.b),q)
    names=[V,V-1,V-x,V-value(y),V-value(u)]
    for pol in (Wf,D):
        h,den=cle(pol)
        names.append(E([subst(zcoef(h,j),q) for j in range(int(h.degrees()[0])+1)],V))
    # Nonzero earlier factors and the literal fifth-clock guards are
    # all that are removed, not any of the old two-zero-fifth curve.
    gg=subst(guard,q)
    for t in names:
        assert t
        gg*=t
    r=val.a
    while True:
        a=r.gcd(gg.a)
        if not a.total_degree():break
        r=ex(r,a)
    assert r.total_degree()==0

def curve2(J,K,guard,H,M,D5):
    k2=zcoef(K,2)
    m=sat(prem(D5,K),guard*k2)
    assert m.degrees()==(1,18,45)
    m0,m1=(zcoef(m,i) for i in (0,1))
    minors=[]
    for js in combinations(range(5),3):
        g=sat(det([M[i][:2]+M[i][3:4] for i in js]),guard*Z)
        minors.append(g)
        r=sat(prem(g,K),guard*k2); assert r.degrees()[0]<=1
        c0,c1=(zcoef(r,i) for i in (0,1))
        assert not ((m1*c0-m0*c1)%J)
    gs=[]
    for n in range(1,6):
        r=sat(prem(H[n],K),guard*k2)
        c0,c1=(zcoef(r,i) for i in (0,1))
        gs.append(sat(m1*c0-m0*c1,guard*k2))
    p0=primitive(sat(res2(J,k2,1),guard))
    p1=primitive(sat(res2(J,m1,1),guard))
    pn=[primitive(sat(res2(J,g,1),guard*k2)) for g in gs]
    qn=[primitive(reduce(lambda a,b:a.gcd(b),[v for j,v in enumerate(pn) if k!=j])) for k in range(5)]
    assert p0.degrees()==(0,0,15) and p1.degrees()==(0,0,82)
    assert all(q.degrees()==(0,0,62) for q in qn)
    return k2,m1,gs,minors,p0,p1,qn
