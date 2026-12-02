#!/usr/bin/env python3
"""Literal algebraic DIRK with diffuse nonzero *old* fifth print."""
from functools import lru_cache
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations
from math import prod
from pathlib import Path
from sys import argv
from sympy import CRootOf, Matrix, Poly, QQ, Rational as Q, oo, symbols

p0=Path(__file__).resolve().parents[1]/"dirk14-degree-seven-half-trapezoid-old"
assert sha256((p0/"SHA256SUMS").read_bytes()).hexdigest()==(
    "dd16c665a825f6554c46d432f0f6b9e9b2fdedead0cb5fc0d58447b46dd37e3b"
)
sp=spec_from_file_location("half_trapezoid_old",p0/"replay.py")
base=module_from_spec(sp)
sp.loader.exec_module(base)
t=base.t
scale=Q(5,6)
origpure=(0,7,9,10,11)


def hull(nodes):
    q=Poly(1,t,domain=QQ)
    for x in nodes:
        q*=Poly(t-x,t,domain=QQ)
    return q


def J(p,k=0):
    return (p*Poly(t**k,t,domain=QQ)).integrate().eval(1)


def powers(x,j):
    return [v**j for v in x]


def geom():
    ep=base.nine_and_copies()
    co=[scale*x for x in ep["c"][:9]+[Q(2,5),Q(1,3),Q(9,10)]]
    h=[scale**3*x for x in ep["h"][:9]]+[Q(0)]*3
    g=[scale**5*x for x in ep["g"][:9]]+[Q(0)]*3
    old=[1-co[i] for i in origpure]
    xs=[Q(j,7) for j in range(6)]+[Q(13,14)]
    B=hull(old)
    V=B*hull(xs)
    den=J(V)
    assert den
    xs.append(J(V,1)/den)
    assert xs[-1]==Q(812697,5314982)
    X=old+xs
    Q13=hull(X)
    assert len(set(X))==13 and min(abs(x-y) for i,x in enumerate(X) for y in X[:i])>Q(79,10000)
    bw=[J(Q13.exquo(Poly(t-x,t,domain=QQ)))/Q13.diff().eval(x) for x in X]
    assert all(abs(x)>Q(19,1000) for x in bw)
    assert all(sum(w*x**j for x,w in zip(X,bw))==Q(1,j+1) for j in range(14))

    labels,w=X[2:],bw[2:]
    Q11=hull(labels)
    theta=[1/Q11.diff().eval(x) for x in labels]
    m=[sum(q*q*x**j/b for x,q,b in zip(labels,theta,w)) for j in range(6)]
    assert m[4]
    s=symbols("s")
    Dn=Poly(2*(m[4]*(m[3]+m[4]*s)-m[5]*(m[2]+m[3]*s)),s,domain=QQ)
    Nm=Poly(m[4]*(m[1]+2*m[2]*s+m[3]*s*s)-m[5]*(m[0]+2*m[1]*s+m[2]*s*s),s,domain=QQ)
    P=m[4]*Nm**2-2*Poly(m[2]+m[3]*s,s,domain=QQ)*Nm*Dn+Poly(m[0]+2*m[1]*s+m[2]*s*s,s,domain=QQ)*Dn**2
    assert P.degree()==4 and P.is_irreducible and P.gcd(Dn).degree()==0
    assert P.count_roots(-oo,oo)==2
    a0,b0=Q(-44034,10000),Q(-44033,10000)
    assert P.count_roots(a0,b0)==1 and P.count_roots(-oo,a0)==0
    assert P.eval(a0)*P.eval(b0)<0
    assert all(P.gcd(Dn*Poly(1+x*s,s,domain=QQ)-x*x*Nm).degree()==0 for x in labels)
    s0=CRootOf(P.as_expr(),0)
    assert a0<s0<b0
    K=QQ.algebraic_field(s0); cv=K.convert
    u=cv(s0)
    ve=lambda p:sum((cv(c)*u**j for (j,),c in p.terms()),K.zero)
    v=-ve(Nm)/ve(Dn)
    e=[K.zero]*2+[cv(q/w)*(K.one+u*cv(x)+v*cv(x*x))/cv(10**8)
                  for q,w,x in zip(theta,w,labels)]
    assert all(e[2:])
    bwf=list(map(cv,bw))
    xf=list(map(cv,X))
    dot=lambda x,y:sum((a*b for a,b in zip(x,y)),K.zero)
    for j in range(8):
        assert not dot(bwf,[x**j*y for x,y in zip(xf,e)])
    for j in range(2):
        assert not dot(bwf,[x**j*y*y for x,y in zip(xf,e)])
    print("Exact separated thirteen-site quadrature and irreducible quartic: eleven live actual fifth prints, linear and square moments paid.",flush=True)
    return locals()


def literal():
    G=geom()
    K,ep,co,h,g,xs,bw,eps=(G[k] for k in ("K","ep","co","h","g","xs","bw","e"))
    cv,O,Z=K.convert,K.one,K.zero
    C=[cv(x) for x in co]
    X=[cv(x) for x in xs]
    dot=lambda x,y:sum((a*b for a,b in zip(x,y)),Z)
    def mul(M,v):return [dot(row,v) for row in M]
    def solve(F,rhs):
        M=[list(a)+[b] for a,b in zip(F,rhs)]
        n=len(rhs)
        assert len(M)==n and all(len(a)==n+1 for a in M)
        for i in range(n):
            j=next(k for k in range(i,n) if M[k][i])
            M[i],M[j]=M[j],M[i]
            p=M[i][i]
            M[i]=[x/p for x in M[i]]
            for j in range(n):
                if j!=i:
                    p=M[j][i]
                    if p:M[j]=[x-p*y for x,y in zip(M[j],M[i])]
        v=[a[-1] for a in M]
        assert mul(F,v)==list(rhs)
        return v
    df=[cv(x*y**3) for x,y in zip(h,co)]
    dirty=base.columns(co,h,g)[6:]
    f6=[list(map(cv,v)) for v in dirty]
    eold=[Z]*12
    wo=[Z]*12
    for i,w,z in zip(origpure,bw[:5],eps[:5]):
        wo[i]=cv(w)
        eold[i]=z
    w=list(map(cv,bw[5:]))
    k5=eps[5:]
    A=[[cv(scale*x) for x in row] for row in ep["rows"][:9]]
    for i in range(9,12):
        cols=list(range(9))+[i]
        M=Matrix([[r[j] for j in cols] for r in base.columns(co,h,g)])
        F=[list(map(cv,row)) for row in M.inv().tolist()]
        tgt=[C[i]**j/cv(j) for j in range(1,7)]+[Z]*4
        tgt[5]+=eold[i]
        x=mul(F,tgt)
        assert mul([list(map(cv,row)) for row in M.tolist()],x)==tgt
        assert x[-1]
        A.append(x[:-1]+[Z]*(i-9)+x[-1:])
    for i,row in enumerate(A):
        assert len(row)==i+1 and sum(row,Z)==C[i]
    rho5=[a-x**6/cv(6) for a,x in zip(mul(A,powers(C,5)),C)]
    rho6=[a-x**7/cv(7) for a,x in zip(mul(A,powers(C,6)),C)]
    rho7=[a-x**8/cv(8) for a,x in zip(mul(A,powers(C,7)),C)]
    for i in origpure:
        assert rho5[i]==eold[i]
        assert all(dot(A[i],v)==Z for v in f6)
        assert all(dot(A[i],powers(C,j))==C[i]**(j+1)/cv(j+1) for j in range(5))
    # This dirty part is exactly an inherited zero-model combination.
    delta=Matrix([K.to_sympy(x-y) for x,y in zip(rho5,eold)])
    assert all(a.is_Rational for a in delta)
    F=Matrix(dirty+[[a*b**3 for a,b in zip(h,co)]]).T
    assert F.rank()==F.row_join(delta).rank()==5
    D=[list(map(cv,row)) for row in Matrix(base.columns(co,h,g,d=7)).T.inv()[:8,:].tolist()]
    fd=mul(D,df); fe=mul(D,eold)
    assert fd[-1]
    ph=[O-x for x in X]
    E=[[x**j for j in range(8)] for x in ph]
    EJ=[[x**(j+1)/cv(j+1) for j in range(8)] for x in ph]
    u=mul(E,fd)
    v=mul(E,mul(D,[x*y for x,y in zip(C,df)]))
    R5=[x-y for x,y in zip(k5,mul(E,fe))]
    # Nontrivial old, genuinely diffuse grade-seven direction.
    assert all(eold[i] for i in (9,10,11)) and all(k5)
    print("Three actual old fifth prints assigned on literal P5+F6 rows; live real degree-seven decoder.",flush=True)

    # Complete actual sixth print and its original mixed order-14 test.
    cross=[wi*ci for wi,ci in zip(w,k5)]
    polds=[1-x for x in C]
    rhs=[-dot(wo,[x**j*a for x,a in zip(polds,rho6)]) for j in range(7)]
    rhs.append(-dot(wo,[a*b for a,b in zip(eold,rho6)]))
    k6=solve([[wi*x**j for wi,x in zip(w,X)] for j in range(7)]+[cross],rhs)
    defect=cv(Q(1,10**9))
    lower=[u,R5,v]
    H=[Z]*8
    H[1]=w[1]*X[1]**3/cv(6)
    target=[-H[1]*a[1] for a in lower]
    target[-1]+=defect
    for Cps in combinations(range(2,8),3):
        try:
            h3=solve([[a[i] for i in Cps] for a in lower],target)
        except StopIteration:
            continue
        for i,a in zip(Cps,h3):
            H[i]=a
        break
    else:raise AssertionError("three original tail pairs not live")
    assert dot(H,u)==dot(H,R5)==Z and dot(H,v)==defect
    raw=[[Z],[X[1]/cv(2)]*2]
    for i in range(2,8):
        inds=[0,1,i]
        val=solve([[X[j]**k for j in inds] for k in range(3)],
                  [X[i],X[i]**2/cv(2),X[i]**3/cv(3)+H[i]/w[i]])
        row=[Z]*(i+1)
        for j,z in zip(inds,val):
            row[j]=z
        raw.append(row)
    def adj(v):
        # Literal raw M acting on unweighted input after multiplication by w.
        return [w[i]*dot(row,v) for i,row in enumerate(raw)]
    def wx(A,cf,Zv):
        # Measured old/new parts without seventh correction, weighted by rho5.
        z=mul(EJ,cf)
        v=adj(k5)
        return (dot(wo,[a*b for a,b in zip(eold,A)])+dot(v,Zv)
                +dot(cross,[b+cf[5]*q+cf[6]*y for b,q,y in zip(z,k5,k6)]))
    Dold=mul(A,df)
    Eold=mul(A,eold)
    zd=[-x for x in u]
    C0=fd[7]*wx(Eold,fe,R5)-fe[7]*wx(Dold,fd,zd)
    for i in range(3,8):
        p=solve([[x**k for x in X[:3]] for k in range(3)],
                [-X[i]**k for k in range(3)])+[Z]*(i-3)+[O]
        assert all(dot(p,powers(X,k))==Z for k in range(3))
        cp=w[i]*dot(p,k5)*(fd[7]*R5[i]+fe[7]*u[i])
        if cp:
            raw[i]=[x-C0*y/cp for x,y in zip(raw[i],p)]
            break
    else:raise AssertionError("no true P2 physical null tap for the second mixed read")
    assert fd[7]*wx(Eold,fe,R5)==fe[7]*wx(Dold,fd,zd)
    for i,row in enumerate(raw):
        assert len(row)==i+1
        for j in range(3):
            assert w[i]*(dot(row,powers(X,j))-X[i]**(j+1)/cv(j+1))==(H[i] if j==2 else Z)
    # The other mixed condition is now affine in the last genuine print.
    k7=[Z]+solve([[w[i]*X[i]**j for i in range(1,8)] for j in range(6)]+[cross[1:]],
                 [-dot(wo,[x**j*a for x,a in zip(polds,rho7)])for j in range(6)]
                 +[-wx(Dold,fd,zd)/fd[7]])
    assert wx(Dold,fd,zd)+fd[7]*dot(cross,k7)==Z
    assert wx(Eold,fe,R5)+fe[7]*dot(cross,k7)==Z
    print("Actual chronological P2 row solve and independent raw null pay both original mixed fifth-print reads.",flush=True)

    # Literal physical N=M^T, with both indices later reversed for forward order.
    N=[[w[j]*raw[j][i]/w[i] if i<=j else Z for j in range(8)] for i in range(8)]
    ND=[mul(N,[row[j] for row in E]) for j in range(8)]
    nold=[]
    for i in range(8):
        c0=[EJ[i][j]-ND[j][i]+({5:k5,6:k6,7:k7}[j][i] if j>=5 else Z) for j in range(8)]
        nold.append([dot(c0,[row[k] for row in D]) for k in range(12)])
    rows=[row+[Z]*(20-len(row)) for row in A]+[nold[i]+[N[i][j] for j in reversed(range(8))]
                                             for i in reversed(range(8))]
    b=wo+list(reversed(w))
    c=C+list(reversed(ph))
    xx=[O-x for x in c]
    e=eold+list(reversed(k5))
    d=df+[Z]*8
    assert all(sum(row,Z)==x and all(v==Z for v in row[i+1:]) for i,(row,x) in enumerate(zip(rows,c)))
    actual=[ [x-y**(k+1)/cv(k+1) for x,y in zip(mul(rows,powers(c,k)),c)] for k in (5,6,7)]
    for r0,old,n in zip(actual,(rho5,rho6,rho7),(k5,k6,k7)):
        assert r0[:12]==old and r0[12:]==list(reversed(n))
    for i in range(20):
        if b[i]:
            assert actual[0][i]==e[i]
    for k,p in zip((7,6,5),actual):
        assert all(dot(b,[x**j*y for x,y in zip(xx,p)])==Z for j in range(k+1))
    assert all(dot(b,[x**j*y*y for x,y in zip(xx,actual[0])])==Z for j in (0,1))
    assert dot(b,[x*y for x,y in zip(actual[0],actual[1])])==Z
    for p in (d,e,actual[0]):
        assert dot(b,[x*y for x,y in zip(actual[0],mul(rows,p))])==Z
    re=mul(rows,e)
    # The new marked current is not the same line as the actual old+new birth.
    i,j=9,10
    assert e[i] and e[j]
    assert any(e[k]*re[i]!=e[i]*re[k] for k in range(20) if b[k])
    error=dot(b,[x*x*y for x,y in zip(c,mul(rows,[x**4*y for x,y in zip(c,mul(rows,powers(c,2)))]))])-O/cv(264)
    assert error==-defect
    print("Full twenty physical rows, all true print moments/squares and three order-14 mixed identities.")
    print("Strict order-11 original mixed defect is -10^-9.")
    return locals()


def all_trees(t):
    b,rows,K=(t[k] for k in ("b","rows","K"))
    O,Z=K.one,K.zero
    def dot(x,y):return sum((a*b for a,b in zip(x,y)),Z)
    @lru_cache(None)
    def av(T):
        v=phi(T)
        return [dot(row,v) for row in rows]
    @lru_cache(None)
    def phi(T):
        vv=[av(S) for S in T]
        return [prod((u[j] for u in vv),start=O) for j in range(20)]
    count=0
    for q in range(1,11):
        for T in base.trees(q):
            assert dot(b,phi(T))==O/K.convert(base.den(T)),T
            count+=1
        print("Original rooted grade",q,"cumulative",count,flush=True)
    assert count==1205
    endpoint=[]
    for q in (13,14):
        nh=0
        for T in base.trees(q):
            if all(base.size(S)<=6 for S in T):
                vv=[av(S) for S in T]
                a=[prod((u[j] for u in vv),start=O) for j in range(20)]
                assert dot(b,a)==O/K.convert(base.den(T)),T
                nh+=1
        endpoint.append(nh)
    assert endpoint==[1301,1983]
    print("Exact 1205 ordinary rooted weights through 10; 1301 and 1983 independent small-child weights at 13/14.",flush=True)


if __name__=="__main__":
    t=literal()
    if "--all-trees" in argv:
        all_trees(t)
