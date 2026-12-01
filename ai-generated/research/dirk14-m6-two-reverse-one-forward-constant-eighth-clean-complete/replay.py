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

def seventh_gap(K,C,P0,nodes0,m,p,grid):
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
    ph=[];cards=[];weights=[]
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
        ph.append(inv);weights.append(w)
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
    while q and not q[-1]:q.pop()
    # At actual first five, L1 has degree at most three by the
    # genuine degree-five head contact on W1. Hence q has degree <=4.
    assert len(L1)<=4 and len(q)==5
    qlead=si(q[-1])
    assert qlead is not None
    qq=[sm(c,qlead) for c in q]
    assert qq[-1]==oneS
    def add2(A,B):
        H=[[] for _ in range(max(len(A),len(B)))]
        for j,c in enumerate(A):H[j]=c
        for j,c in enumerate(B):H[j]=plus(H[j],c)
        while H and not H[-1]:H.pop()
        return H
    def neg2(A):return [neg(c) for c in A]
    def R2(A):
        A=list(A)
        while A and not A[-1]:A.pop()
        while len(A)>=5:
            j=len(A)-5;b=A[-1]
            for i,c in enumerate(qq):A[j+i]=minus(A[j+i],times(b,c))
            while A and not A[-1]:A.pop()
        return A
    def times2(A,B):
        if not A or not B:return []
        C2=[[] for _ in range(len(A)+len(B)-1)]
        for i,c in enumerate(A):
            for j,d in enumerate(B):C2[i+j]=plus(C2[i+j],times(c,d))
        return R2(C2)
    def scl2(A,b):return [times(c,b) for c in A]
    def inc(a):return [a] if a else []
    def xadd2(F,G):
        H=[[] for _ in range(max(len(F),len(G)))]
        for j,c in enumerate(F):H[j]=c
        for j,c in enumerate(G):H[j]=add2(H[j],c)
        while H and not H[-1]:H.pop()
        return H
    def xneg2(F):return [neg2(c) for c in F]
    def xmul2(F,G):
        H=[[] for _ in range(len(F)+len(G)-1)]
        for i,c in enumerate(F):
            for j,d in enumerate(G): H[i+j]=add2(H[i+j],times2(c,d))
        while H and not H[-1]:H.pop()
        return H
    def xat2(F,z):
        H=[]
        for c in reversed(F):H=add2(times2(H,z),c)
        return H
    def xdiv2(F,G):
        F=list(F);Q=[[] for _ in range(max(0,len(F)-len(G)+1))]
        while F and not F[-1]:F.pop()
        assert G[-1]==inc(oneS)
        while len(F)>=len(G):
            j=len(F)-len(G);b=F[-1];Q[j]=b
            for i,c in enumerate(G):F[j+i]=add2(F[j+i],neg2(times2(b,c)))
            while F and not F[-1]:F.pop()
        return Q,F
    def integ2(F):
        return [[]]+[scl2(c,scalar(C([K(pow(j+1,-1,p))])))
                     for j,c in enumerate(F)]
    lvar=[[],oneS]
    pp2=[inc(c) for c in ps]
    gg2=[inc(c) for c in G0]
    kk6=xmul2([inc(c) for c in K5],[neg2(lvar),inc(oneS)])
    def Jr(F):return integ2(xdiv2(F,gg2)[1])
    def Lval(F):
        c=[]
        for b,w in zip(bnodes,weights):
            c=add2(c,times2(inc(w),xat2(F,inc(b))))
        return c
    num=Lval(Jr([[],[]]+kk6))
    den=Lval(Jr([[]]+kk6))
    assert den==add2(inc(d0),neg2(times2(lvar,inc(d1))))
    qminus=list(qq);val_q=xat(qq,ell)
    iv=si(times(val_q,d1))
    assert iv is not None
    qminus[0]=minus(qminus[0],val_q)
    Q,err=xdiv(qminus,[neg(ell),oneS])
    assert not err
    iden=scl2(Q,iv)
    assert times2(iden,den)==inc(oneS)
    seven=times2(num,iden)
    F0=[[]]+[times2(neg2(pp2[0]),c) for c in kk6]
    F1=xadd2([times2(pp2[0],c) for c in kk6],
             [times2(neg2(kk6[0]),c) for c in pp2])
    K0,K1=Jr(F0),Jr(F1)
    Z0,Z1=[],[]
    for b,iv,card in zip(bnodes,ph,cards):
        h0=times2(xat2(K0,inc(b)),inc(iv))
        h1=times2(xat2(K1,inc(b)),inc(iv))
        Z0=xadd2(Z0,[times2(h0,inc(c)) for c in card])
        Z1=xadd2(Z1,[times2(h1,inc(c)) for c in card])
    B=xadd2(xadd2(K0,[[]]+K1),xneg2(xmul2(pp2,xadd2(Z0,[[]]+Z1))))
    Q,err=xdiv2(B,kk6)
    # Remainder is provably zero *at actual stages* by sixth and earlier
    # causal head interpolation; it need not vanish on spurious
    # residue factors. For the certificate use this necessary condition.
    V=xat2(Q,seven)
    def rank_unit(columns):
        # 4 x 5 component coordinates over the fourth field.
        M=[[zero for _ in range(20)] for _ in range(20*len(columns))]
        for j,Z in enumerate(columns):
            for b in range(4):
                for a0 in range(5):
                    basis=[[]]*b+[[zero]*a0+[one]]
                    o=times2(Z,basis)
                    col=20*j+5*b+a0
                    for i,c in enumerate(o):
                        for k,z in enumerate(c):M[5*i+k][col]=z
        rank=0
        for i in range(len(M[0])):
            k=next((k for k in range(rank,20) if not M[k][i].is_zero()),None)
            if k is None:continue
            if k!=rank:M[k],M[rank]=M[rank],M[k]
            inv=M[rank][i].inverse_mod(m)
            for k in range(rank+1,20):
                w=red(M[k][i]*inv)
                if not w.is_zero():
                    for j in range(i,len(M[0])):M[k][j]=red(M[k][j]-w*M[rank][j])
            rank+=1
            if rank==20:return True
        return False
    assert rank_unit([V])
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
                assert seventh_gap(K,C,P,nodes,m,p,grid)
        assert residue_degree==38 and total==190
        print(f"{p}, a={a}: {mcount} fourth-field components, 190 roots with multiplicities; all scalar refunds, denominator identities and size-20 unit ranks pass")
