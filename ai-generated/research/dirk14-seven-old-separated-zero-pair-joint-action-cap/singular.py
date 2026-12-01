"""Audit the original surviving h rank strata on the two visible pivot planes."""
from h_pencil import o,ring,det
from d2_join import eqs
from itertools import combinations
from functools import reduce

def dg(p):return max(map(sum,p),default=-1)

def restrict(G,P,C,b,q):
    Z,O=G.Z,G.O
    Q,s,t=ring("s,t",G.K)
    C0=[q.get(tuple(i==j for i in range(3)),Z)for j in range(3)]
    i=next(i for i,a in enumerate(C0)if a)
    J=[j for j in range(3)if j!=i]
    A=[None]*3
    A[J[0]],A[J[1]]=s,t
    A[i]=-(Q.one*q.get((0,0,0),Z)+s*C0[J[0]]+t*C0[J[1]])/C0[i]
    change=lambda p:sum((reduce(lambda a,b:a*b,(u**j for u,j in zip(A,m)),Q.one)*a
                         for m,a in p.items()),Q.zero)
    return Q,[[change(p)for p in a]for a in C],[change(p)for p in b],A,change

def small_rank(G,Q,C,b):
    Z,O=G.Z,G.O
    ev=lambda p,x:sum((a*(x[0]**i if i else O)*(x[1]**j if j else O)for (i,j),a in p.items()),Z)
    deg=dg
    rk=0
    for x in [(Z,Z),(O,Z),(Z,O),(O,O),(-O,O),(O,-O)]:
        c=[[ev(p,x)for p in r]for r in C]
        rs=[];cs=[];acc=[]
        for i,r in enumerate(c):
            if o.rank(acc+[r])>len(acc):rs.append(i);acc.append(r)
        if len(rs)<=rk:continue
        ac=[]
        for j,v in enumerate(zip(*acc)):
            if o.rank(ac+[v])>len(ac):cs.append(j);ac.append(v)
        I,J,rk=rs,cs,len(rs)
    if not rk:
        assert all(not a for r in C for a in r)
        return 0,Q.one,b,b
    d=lambda a,i,j:det([[a[x][y]for y in j]for x in i],Q)
    OR=[i for i in range(len(C))if i not in I]
    OC=[j for j in range(len(C[0]))if j not in J]
    m=d(C,I,J)
    assert m and all(not d(C,[*I,i],[*J,j])for i in OR for j in OC)
    M=[r+[p]for r,p in zip(C,b)]
    ds=[d(M,[*I,i],[*J,len(C[0])])for i in OR]
    g=reduce(lambda p,q:p.gcd(q),ds,Q.zero)
    print("Pole h-plane generic coefficient rank / pivot / aug degrees/gcd / pivot overlap",
          rk,deg(m),list(map(deg,ds)),deg(g),deg(g.gcd(m)),flush=True)
    if g:
        EE=[p.exquo(g)for p in ds]
        print("Restricted h-plane augmented reduced degrees",list(map(deg,EE)),flush=True)
        assert g.monic()==m.monic()
    else:EE=ds
    return rk,m,ds,EE

def exact_h(L):
    dat,mat,piv,ap,lin,ch,hd=L
    T,N,h,hi,di,K=dat
    G=T.G;Z,O=G.Z,G.O
    P,C,b,ev=mat
    mm=[C[i][j]*C[k][l]-C[i][l]*C[k][j]
        for i,k in combinations(range(4),2)for j,l in combinations(range(len(K)),2)]
    g=reduce(lambda a,b:a.gcd(b),mm,P.zero)
    q=piv.exquo(g)
    assert dg(g)==dg(q)==1 and dg(g.gcd(q))==0
    out=[]
    for plane in (g,q):
        Q,c,rr,A,F=restrict(G,P,C,b,plane)
        rk,m,ds,EE=small_rank(G,Q,c,rr)
        cg=reduce(lambda a,b:a.gcd(b),(p for r in c for p in r),Q.zero)
        if rk==1:
            assert dg(cg)==1 and m.monic()==cg.monic()
        else:
            assert dg(F(g))==1 and m.monic()==(F(g)**2).monic()
        assert all(dg(p)==1 for p in EE)
        E=[[f.get((1,0),Z),f.get((0,1),Z)]for f in EE]
        rhs=[-f.get((0,0),Z)for f in EE]
        sol=G.affine(E,rhs)
        assert o.rank(E)==2
        if rk==1:
            assert o.rank([r+[v]for r,v in zip(E,rhs)])==3
        else:
            assert sol[:2]==(2,2) and sol[2] is not None and not sol[3]
        ee=lambda p,xy:sum((v*(xy[0]**i if i else O)*(xy[1]**j if j else O)for (i,j),v in p.items()),Z)
        if sol[2] is not None:
            assert not sol[3]
            assert ee(m,sol[2])
            tcoords=[ee(v,sol[2])for v in A]
            assert not ev(piv,tcoords)
            out.append((rk,tcoords))
        # A rank drop on the second plane is exactly on the first.
        if rk==2:continue
        # Test all points of the rank-zero subline of the first plane.
        assert dg(cg)==1
        V,z=ring("z",G.K)
        cs,ct,c0=(cg.get(x,Z)for x in [(1,0),(0,1),(0,0)])
        if cs:S,V0=-(V.one*c0+z*ct)/cs,z
        else:
            assert ct
            S,V0=z,-V.one*c0/ct
        sb=lambda p:sum((S**i*V0**j*v for (i,j),v in p.items()),V.zero)
        assert all(not sb(p)for r in c for p in r)
        p=reduce(lambda d,e:d.gcd(e),map(sb,rr),V.zero)
        assert p and dg(p)==0
        print("Original rank-one h plane and its rank-zero subline both excluded.",flush=True)
    assert len(out)==1 and out[0][0]==2
    print("The other h-pivot plane gives exactly one genuine rank-two h.",flush=True)
    return out[0][1]


def raw_section(L,a):
    data,M,piv,ap,lin,ch,hd=L
    T,N,h,hi,di,K=data
    G=T.G;Z=G.Z
    q=T.add(N,[G.dot(z,a)for z in zip(*di)])
    h1=T.atr(q,T.d)
    assert h1==[v+G.dot(z,a)for v,z in zip(h,zip(*hi))]
    E,_=T.extra
    F=E+T.hlin+[T.duald(v,h1)for v in T.rep[0]]
    rhs=[Z]*(len(E)+13)+[-G.dot(h1,T.act(q,v))for v in T.rep[0]]
    f=G.affine(F,rhs)
    assert f[:2]==(39,39) and len(f[3])==6
    N1=T.add(q,f[2])
    assert T.atr(N1,T.d)==h1 and not any(G.dot(T.atr(N1,h1),z)for z in T.P[0])
    assert h1[2]+h1[-1] and o.rank([a,lin])==1 and any(a)
    drows=[T.dual(z,2)for z in T.coord]
    im=[];its=[]
    for k in f[3]:
        v=[G.dot(r,k)for r in drows]
        if o.rank(im+[v])>len(im):im.append(v);its.append(k)
    ki=G.affine(F+drows,[Z]*(len(F)+13))
    assert len(im)==2 and ki[:2]==(41,41) and len(ki[3])==4
    x,y=T.xx[-1],T.xx[-2]
    lam=2*(3*x-y)*(x-y)/(3*x*x)
    eta=x*(G.q(4,3)-lam)
    df=[a-lam*b-eta*d for a,b,d in zip(T.defect(N1,2),h1,T.d)]
    assert o.rank(im+[df])==3
    return T,N1,h1,im,its,ki[3],df


def finish(L):
    a=exact_h(L)
    U=raw_section(L,a)
    T=U[0];G=T.G;Z=G.Z
    P,C,b,ev,piv,aug,g,r=eqs(U)
    E=[[f.get((1,0),Z),f.get((0,1),Z)]for f in r]
    rhs=[-f.get((0,0),Z)for f in r]
    assert o.rank(E)==2 and o.rank([u+[v]for u,v in zip(E,rhs)])==3
    d0,d1,d2=(g.get(k,Z)for k in [(0,0),(1,0),(0,1)])
    Q,v=ring("v",G.K)
    if d1:
        S,V=-(Q.one*d0+v*d2)/d1,v
    else:
        assert d2
        S,V=v,-Q.one*d0/d2
    sub=lambda p:sum((S**i*V**j*a for (i,j),a in p.items()),Q.zero)
    assert all(not sub(p)for row in C for p in row)
    q=reduce(lambda a,b:a.gcd(b),map(sub,b),Q.zero)
    assert q and dg(q)==0
    print("The lone exceptional h fails D2 on both its regular branch and the original rank-zero pole.",flush=True)
