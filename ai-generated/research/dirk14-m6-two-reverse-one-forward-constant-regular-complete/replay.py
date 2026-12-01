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

def ninth(K,C,P0,nodes0,m,p,grid,U0,V0):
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
    bnodes=[scalar(t) for t in aa]+[[zero,one]]
    ps=[scalar(c) for c in P]
    U=[scalar(C([K(c)])) for c in U0]
    V=[scalar(C([K(c)])) for c in V0]
    def xat(F,z):
        a=[]
        for c in reversed(F): a=add(sm(a,z),c)
        return a
    Kders=[]
    for i,b in enumerate(bnodes):
        v=oneS
        for j,t in enumerate(bnodes):
            if i!=j:
                dif=psub(b,t); assert si(dif) is not None
                v=sm(v,dif)
        Kders.append(v)
    cc=[[] for _ in range(4)]
    weights=[]
    for b,der in zip(bnodes,Kders):
        inv=si(sm(xat(ps,b),der));assert inv is not None
        wt=sm(sm(b,xat(U,b)),inv)
        weights.append(wt)
        pw=oneS
        for j in range(4):
            for k in range(j+1,5):
                cc[k-1-j]=add(cc[k-1-j],sm(sm(wt,pw),V[k]))
            pw=sm(pw,b)

    # Independent synthetic quotient and direct interpolation scalar check.
    for eta in (0,1,2,3):
        Q=[0]*4;Q[3]=V0[4]
        for j in range(2,-1,-1):Q[j]=(V0[j+1]+eta*Q[j+1])%p
        data=[scalar(C([K(v)])) for v in Q]
        vv=[]
        for b,w in zip(bnodes,weights):vv=add(vv,sm(w,xat(data,b)))
        assert vv==xat(cc,scalar(C([K(eta)])))

    def matrix_rank(M):
        n=len(M)
        assert all(len(a)==n for a in M)
        for i in range(n):
            j=next((j for j in range(i,n) if not M[j][i].is_zero()),None)
            if j is None:return False
            if j!=i:M[j],M[i]=M[i],M[j]
            K0=M[i][i].inverse_mod(m)
            for j in range(i+1,n):
                v=red(M[j][i]*K0)
                if not v.is_zero():
                    for k in range(i,n):M[j][k]=red(M[j][k]-v*M[i][k])
        return True

    # Direct padded Sylvester size 7 expanded over T on S^7.
    NN=[[[] for _ in range(7)] for _ in range(7)]
    for j in range(3):NN[j][j:j+5]=V[::-1]
    for j in range(4):NN[j+3][j:j+4]=cc[::-1]
    M=[[zero for _ in range(35)] for _ in range(35)]
    for i,row in enumerate(NN):
        for j,Z in enumerate(row):
            for b in range(5):
                Y=R(shift(b,Z))
                for k,c in enumerate(Y):M[5*i+k][5*j+b]=c
    assert matrix_rank(M)

    # Independent norm test: multiplication by the contact in S[eta]/V.
    vm=[scalar(C([K(int(c)*pow(V0[-1],-1,p))])) for c in V0]
    assert vm[-1]==oneS
    MM=[[zero for _ in range(20)] for _ in range(20)]
    for j in range(4):
        for b in range(5):
            coeff=[[]]*j+[R(shift(b,Z)) for Z in cc]
            while len(coeff)>=5:
                k=len(coeff)-5;z=coeff[-1]
                for i,c in enumerate(vm):coeff[k+i]=psub(coeff[k+i],sm(z,c))
                coeff.pop()
            for i,Z in enumerate(coeff):
                for k,c in enumerate(Z):MM[5*i+k][5*j+b]=c
    assert matrix_rank(MM)
    return True

def fixed_UV(a,grid,p):
    def prim(F,t):
        return sum(c*pow(t,j+2,p)*pow(j+2,-1,p) for j,c in enumerate(F))%p
    P=[0]*6;P[-1]=429
    for j in range(4,-1,-1):P[j]=(D[j+1]+a*P[j+1])%p
    assert (D[0]+a*P[0])%p==0
    U=[0]*5;V=[0]*5;guards=[];Ta=prim(P,a)
    for b in grid:
        if b==a:continue
        B=[0]*5;B[-1]=P[-1]
        for j in range(3,-1,-1):B[j]=(P[j+1]+b*B[j+1])%p
        assert (P[0]+b*B[0])%p==0
        d=(prim(B,a)-Ta*pow(a-b,-1,p))%p
        assert d and b
        L=[1];den=1
        for c in grid:
            if c in (a,b):continue
            L=[((L[j-1] if j else 0)-c*(L[j] if j<len(L) else 0))%p
               for j in range(len(L)+1)]
            den=den*(b-c)%p
        di=pow(den,-1,p)
        uu=-pow(d,-1,p)%p
        vv=-d*prim(P,b)*pow(b,-1,p)%p
        for j,c in enumerate(L):
            U[j]=(U[j]+uu*di*c)%p
            V[j]=(V[j]+vv*di*c)%p
        guards.append((b,d))
    assert V[-1] and len(guards)==5
    for b,d in guards:
        assert ev(U,b)*d%p==p-1
        assert (b*ev(V,b)+d*prim(P,b))%p==0
    return U,V

for p in (1237,1361,202751,202987):
    assert all(p%d for d in range(2,isqrt(p)+1)) and (2*3*5*7*429)%p
    grid=[a for a in range(p) if ev(D,a)%p==0]
    assert len(grid)==6 and 0 not in grid and 1 not in grid
    for a in grid:
        U,V=fixed_UV(a,grid,p)
        mcount=total=residue_degree=0
        for K,C,P,nodes in first_fibre(a,p):
            residue_degree+=K.degree()
            for m,n in fourth(K,C,P,nodes,p):
                mcount+=1;total+=K.degree()*m.degree()*n
                assert ninth(K,C,P,nodes,m,p,grid,U,V)
        assert residue_degree==38 and total==190
        print(f"{p}, a={a}: {mcount} fourth-field components, 190 roots with multiplicities; fixed quartic leading unit, size-35 resultant and independent size-20 norm full rank")
