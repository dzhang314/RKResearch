#!/usr/bin/env python3
from itertools import permutations
from math import isqrt
from flint import fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
D=(1,-27,225,-825,1485,-1287,429)

def ev(f,x):
    y=x*0
    for c in reversed(f):y=y*x+c
    return y

def first_fibre(a,p):
    C=fmpz_mod_mpoly_ctx.get(("r","u"),modulus=p);r,u=C.gens()
    H=1+r*r-4*r;g=-r*(1+r);W=3*g**4*H-4*(1+r)*g**3*H**2+6*r*g*g*H**3
    guard=r**15*(r-1)**17*(2*r-1)**10*(r-2)**5
    P=[0]*6;P[-1]=429
    for i in range(4,-1,-1):P[i]=(D[i+1]+a*P[i+1])%p
    f=sum(c*u**j*((2*r-1)*r**j-r**3*(2-r)) for j,c in enumerate(P))
    f2=sum(c*u**j*((2*r-1)*g**j*H**(5-j)-W) for j,c in enumerate(P))
    R,Z=divmod(f.resultant(f2,"u"),guard);assert Z.is_zero()
    D0=r*(r-1)*(r+1)*(2*r-1)*(r-2)*H*(5*r*r-14*r+5)*(3*r*r-7*r+3)*(2*r*r+r+2)
    assert R.degrees()==(38,0) and R.gcd(D0).is_one()
    Ct=fmpz_mod_poly_ctx(p);co=R.to_dict();Fp=Ct([int(co.get((j,0),0)) for j in range(39)])
    unit,ir=Fp.factor()
    proof=Ct([int(unit)])
    for m,n in ir:proof*=m**n
    assert proof==Fp
    assert all(n==1 for _,n in ir) and sum(m.degree() for m,n in ir)==38
    for pol,n in ir:
        K=fq_default_ctx(modulus=pol);rr=K.gen();C=fq_default_poly_ctx(K)
        HH=1+rr*rr-4*rr;gg=-rr*(1+rr);WW=3*gg**4*HH-4*(1+rr)*gg**3*HH**2+6*rr*gg*gg*HH**3
        A=C([c*((2*rr-1)*rr**j-rr**3*(2-rr)) for j,c in enumerate(P)])
        B=C([c*((2*rr-1)*gg**j*HH**(5-j)-WW) for j,c in enumerate(P)])
        F=A.gcd(B)
        assert F.degree()==1
        uu=-F[0]/F[1];vv=rr*uu;zz=gg*uu/HH
        assert not uu.is_zero() and all(not ev(P,t).is_zero() for t in (uu,vv,zz))
        assert not (uu-vv).is_zero() and not (uu-zz).is_zero() and not (vv-zz).is_zero()
        yield K,C,tuple(K(c) for c in P),(uu,vv,zz)

def fourth(K,C,P,nodes,p):
    u,v,z=nodes
    s=C.gen()
    K3=C([1])
    for y in nodes:K3*=s-y
    M=[C([0]) for _ in range(5)]
    for i in range(4):
        M[i]-=s*K3[i]; M[i+1]+=K3[i]
    C1=u*v*z*s
    W=[C([0]) for _ in range(6)]
    for i in range(6):
        W[i]+=C1*P[i]
        if i<5:W[i]-=M[i]*P[0]
        if i>0:W[i]-=M[i-1]*C1*P[-1]
    assert W[-1].is_zero() and W[0].is_zero()
    J=[C([0])]+[W[i]*pow(i+1,-1,p) for i in range(5)]
    pu,pv,pt=ev(P,u),ev(P,v),ev(P,s)
    ju,jv,jt=ev(J,u),ev(J,v),ev(J,s)
    D=(v-u)*pu*pv*jt+pt*(ju*pv*(s-v)+jv*pu*(u-s))
    F,err=divmod(D,K3)
    assert err.is_zero() and F.degree()==5
    assert F.gcd(s*K3*pt).is_one()
    unit,roots=F.factor()
    proof=C([unit])
    for m,n in roots:
        assert m.is_irreducible()
        proof*=m**n
    assert proof==F
    assert sum(m.degree()*n for m,n in roots)==5
    return roots

P5=tuple(((-1)**sum(s[i]>s[j] for i in range(5) for j in range(i+1,5)),s)
            for s in permutations(range(5)))

def eighth(K,C,P0,nodes0,m,p,grid,a):
    # Ring elements are degree < deg(m) polys in the fourth head clock.
    # Each m is irreducible over K from actual factorization in fourth().
    def red(a):return a%m
    zero=C([0]);one=C([1]);aa=[C([a]) for a in nodes0]+[red(C.gen())]
    P=[C([c]) for c in P0]
    def trim(f):
        while f and f[-1].is_zero():f.pop()
        return f
    def add(f,g):
        A=[zero]*max(len(f),len(g))
        for i,a in enumerate(f):A[i]=a
        for i,a in enumerate(g):A[i]=A[i]+a
        return trim(A)
    def neg(f):return [-a for a in f]
    def sc(a,f):return trim([red(a*b) for b in f])
    def mul(f,g):
        if not f or not g:return []
        A=[zero]*(len(f)+len(g)-1)
        for i,a in enumerate(f):
            if not a.is_zero():
                for j,b in enumerate(g):
                    A[i+j]=A[i+j]+a*b
        return trim([red(v) for v in A])
    def shift(n,f):return [zero]*n+f if f else []
    def value(f,t):
        out=[]
        for c in reversed(f):out=add(sc(t,out),c)
        return out
    def val_s(f):
        out=[]
        for i,a in enumerate(f):out=add(out,shift(i,a))
        return out
    def scalar(x):
        return [x] if not x.is_zero() else []
    def make_det(F):
        out=[]
        for sign,s in P5:
            v=[one]
            for i in range(5):
                v=mul(v,F[i][s[i]])
            out=add(out,v if sign==1 else neg(v))
        return out
    def psub(f,g):
        return add(f,neg(g))
    def divide_lin(f,b):
        # Divide by s-b over the fourth-clock field, never call it on garbage.
        h=[zero]*(len(f)-1)
        assert h
        h[-1]=f[-1]
        for j in range(len(h)-2,-1,-1):
            h[j]=red(f[j+1]+b*h[j+1])
        assert red(f[0]+b*h[0]).is_zero()
        return h

    K4=[one]
    for t in aa:K4=mul(K4,[-t,one])
    C0=[zero,-K4[0]]
    M=[[] for _ in range(6)] # coeff in x, entries polynomials in s
    for j,d in enumerate(K4):
        M[j]=add(M[j],[zero,-d])
        M[j+1]=add(M[j+1],[d])
    # W5 = (-s)*K4(0) P - P(0)*K4(x)*(x-s).
    W5=[add(sc(P[j],C0),sc(-P[0],M[j])) for j in range(6)]
    assert not W5[0]
    J5=[[]]+[sc(C([K(pow(j+1,-1,p))]),w) for j,w in enumerate(W5)]
    J6=[[],[]]+[sc(C([K(pow(j+2,-1,p))]),w) for j,w in enumerate(M)]
    def scalar_columns(roots,where):
        # Columns x^l P(x) with l=where,...,where+3, kept as s polynomials.
        return [([scalar(red(t**j*ev(P,t))) for j in range(where,where+4)])
                for t in roots]+[[shift(j,P) for j in range(where,where+4)]]
    MF=scalar_columns(aa,0)
    MG=scalar_columns(aa,1)
    for i,t in enumerate(aa):
        MF[i].append(value(J5,t));MG[i].append(value(J6,t))
    MF[-1].append(val_s(J5));MG[-1].append(val_s(J6))
    f,g=make_det(MF),make_det(MG)
    for t in aa:f,g=divide_lin(f,t),divide_lin(g,t)
    assert len(f)<=6 and len(g)<=7
    assert len(f)==6
    def valueS(F,z):
        out=zero
        for c in reversed(F):out=red(out*z+c)
        return out
    assert all(not valueS(f,t).is_zero() for t in [zero]+aa)
    assert all(not valueS(f,C([K(q)])).is_zero()
               for q in grid if ev(P0,K(q)).is_zero())
    assert len(f)==6 and g
    # Independently rule out a common finite residue with Euclidean division.
    def remS(F,G):
        F=list(F)
        inv=G[-1].inverse_mod(m)
        while len(F)>=len(G):
            k=len(F)-len(G); a=red(F[-1]*inv)
            for j,b in enumerate(G): F[j+k]=red(F[j+k]-a*b)
            trim(F)
        return F
    ftest,gtest=list(f),list(g)
    while gtest: ftest,gtest=gtest,remS(ftest,gtest)
    assert len(ftest)==1
    assert len(f)==6
    def divS(A,B):
        A=trim(list(A));B=trim(list(B))
        Q=[zero]*max(0,len(A)-len(B)+1)
        iv=B[-1].inverse_mod(m)
        while len(A)>=len(B):
            j=len(A)-len(B)
            Q[j]=c=red(iv*A[-1])
            for i,b in enumerate(B):A[i+j]=red(A[i+j]-c*b)
            trim(A)
        return trim(Q),A
    def R(A):
        return divS(A,f)[1]
    def sm(A,B):
        return R(mul(A,B))
    def si(A):
        u,v=f,R(A);lo,hi=[],[one]
        while v:
            q,w=divS(u,v)
            lo,hi=hi,psub(lo,mul(q,hi))
            u,v=v,w
        if len(u)!=1:
            return None
        ans=R(sc(u[0].inverse_mod(m),lo))
        assert sm(A,ans)==[one]
        return ans
    oneS=[one]
    zS=[]
    bnodes=[scalar(t) for t in aa]+[[zero,one]]
    ps=[scalar(c) for c in P]
    assert all(si(b) is not None for b in bnodes)
    def plus(A,B):return add(A,B)
    def times(A,B):return sm(A,B)
    def minus(A,B):return psub(A,B)
    def by(A,c):return sc(C([K(c)]),A)
    def xplus(F,G):
        H=[[] for _ in range(max(len(F),len(G)))]
        for i,t in enumerate(F):H[i]=t
        for i,t in enumerate(G):H[i]=plus(H[i],t)
        while H and not H[-1]:H.pop()
        return H
    def xneg(F):return [neg(t) for t in F]
    def xmul(F,G):
        H=[[] for _ in range(len(F)+len(G)-1)]
        for i,t in enumerate(F):
            for j,v in enumerate(G):H[i+j]=plus(H[i+j],times(t,v))
        return H
    def xat(F,z):
        a=[]
        for c in reversed(F):a=plus(times(a,z),c)
        return a
    def integ(F):return [[]]+[by(c,pow(i+1,-1,p)) for i,c in enumerate(F)]
    def xdiv(F,G):
        F=list(F);Q=[[] for _ in range(max(0,len(F)-len(G)+1))]
        while F and not F[-1]:F.pop()
        assert G[-1]==oneS
        while len(F)>=len(G):
            k=len(F)-len(G);Q[k]=b=F[-1]
            for j,c in enumerate(G):F[j+k]=minus(F[j+k],times(b,c))
            while F and not F[-1]:F.pop()
        return Q,F
    K5=[oneS]
    for b in bnodes:K5=xmul(K5,[neg(b),oneS])
    p6=[[]]+K5
    G0=[[]]+[scalar(C([K(d*pow(429,-1,p))])) for d in D]
    p7=xplus([[],[]]+K5,xneg(G0))
    assert len(p7)<=7
    J6=integ(p6);J7=integ(p7)
    d0,d1=[],[]
    ph=[];cards=[]
    for b in bnodes:
        pb=xat(ps,b)
        K5b,err=xdiv(K5,[neg(b),oneS])
        assert not err
        lci=si(xat(K5b,b))
        inv=si(pb)
        assert lci is not None and inv is not None
        card=[times(c,lci) for c in K5b]
        w=si(times(xat(K5b,b),times(b,pb)))
        assert w is not None
        cards.append(card)
        ph.append(inv)
        d0=plus(d0,times(w,xat(J7,b)))
        d1=plus(d1,times(w,xat(J6,b)))
    di=si(d1)
    assert di is not None
    ell=times(d0,di)
    W0=[[]]+[times(neg(ps[0]),x) for x in K5]
    W1=xplus([times(ps[0],c) for c in K5],[times(neg(K5[0]),c) for c in ps])
    assert not W0[0] and not W1[0]
    J0,J1=integ(W0),integ(W1)
    L0,L1=[],[]
    for b,iv,card in zip(bnodes,ph,cards):
        lam0,lam1=times(xat(J0,b),iv),times(xat(J1,b),iv)
        L0=xplus(L0,[times(lam0,x) for x in card])
        L1=xplus(L1,[times(lam1,x) for x in card])
    A=xplus(xplus(J0,[[]]+J1),xneg(xmul(ps,xplus(L0,[[]]+L1))))
    q,err=xdiv(A,K5)
    assert not err
    # Also check the exact interpolation relation at each earlier head.
    for b in bnodes:
        assert not xat(A,b)
    U0=[0]*5
    def prim(CS,t):
        return sum(c*pow(t,j+2,p)*pow(j+2,-1,p) for j,c in enumerate(CS))%p
    def sdiv(F,a,p):
        B=[0]*(len(F)-1);B[-1]=F[-1]%p
        for j in range(len(B)-2,-1,-1): B[j]=(F[j+1]+a*B[j+1])%p
        assert (F[0]+a*B[0])%p==0
        return B
    PP=sdiv(D,a,p);TA=prim(PP,a)
    for b in grid:
        if b==a:continue
        d=(prim(sdiv(PP,b,p),a)-TA*pow(a-b,-1,p))%p
        assert d
        L=[1];den=d
        for c in grid:
            if c in (a,b):continue
            L=[((L[j-1] if j else 0)-c*(L[j] if j<len(L) else 0))%p
               for j in range(len(L)+1)]
            den=(den*(b-c))%p
        inv=pow(den,-1,p)
        for j,c in enumerate(L):U0[j]=(U0[j]-inv*c)%p
    U=[scalar(C([K(c)])) for c in U0]
    cl=[ps,[[]]+ps,[[],[]]+ps,[[]]+U,[[],[]]+U,[[],[],[]]+U]
    mat=[[xat(v,b) for v in cl] for b in bnodes]
    F=[]
    for j,V in enumerate(cl):
        co=[]
        cols=[i for i in range(6) if i!=j]
        for sig,sg in P5:
            term=oneS
            for i in range(5): term=times(term,mat[i][cols[sg[i]]])
            co=plus(co,term if sig==1 else neg(term))
        if (5+j)%2:co=neg(co)
        F=xplus(F,[times(co,c) for c in V])
    G,err=xdiv(F,K5)
    assert not err
    while q and not q[-1]:q.pop()
    while G and not G[-1]:G.pop()
    assert len(q)<=6 and len(G)<=3
    # Sylvester size 7 over S, then represent multiplication
    # by each S coefficient on its five-dimensional basis.
    q=q+[[]]*(6-len(q));G=G+[[]]*(3-len(G))
    N=[[[] for _ in range(7)] for _ in range(7)]
    for j in range(2):N[j][j:j+6]=q[::-1]
    for j in range(5):N[j+2][j:j+3]=G[::-1]
    M=[[zero for _ in range(35)] for _ in range(35)]
    for i,row in enumerate(N):
        for j,Z in enumerate(row):
            if not Z:continue
            # product with s^b in the explicit fifth quotient
            for b in range(5):
                Y=R(shift(b,Z))
                for l,c in enumerate(Y):M[5*i+l][5*j+b]=c
    for i in range(35):
        k=next((j for j in range(i,35) if not M[j][i].is_zero()),None)
        assert k is not None
        if k!=i:M[k],M[i]=M[i],M[k]
        iv=M[i][i].inverse_mod(m)
        for j in range(i+1,35):
            w=red(M[j][i]*iv)
            if not w.is_zero():
                for l in range(i,35):M[j][l]=red(M[j][l]-w*M[i][l])
    return True

for p in (1237,1361,202751,202987):
    assert all(p%d for d in range(2,isqrt(p)+1)) and (2*3*5*7*429)%p
    grid=[a for a in range(p) if ev(D,a)%p==0]
    assert len(grid)==6 and 0 not in grid and 1 not in grid
    for a in grid:
        mcount=total=residue_degree=0
        for K,C,P,nodes in first_fibre(a,p):
            residue_degree+=K.degree()
            for m,n in fourth(K,C,P,nodes,p):
                mcount+=1;total+=K.degree()*m.degree()*n
                assert eighth(K,C,P,nodes,m,p,grid,a)
        assert residue_degree==38 and total==190
        print(f"{p}, a={a}: {mcount} fourth-field components, 190 roots with multiplicities; all padded size-7 multiplication blocks have rank 35")
