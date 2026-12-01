#!/usr/bin/env python3
"""Fifth clean: exact universal guard factors and two finite-field contact resultants."""
from math import isqrt, prod
from sys import argv
from flint import fmpz_mpoly_ctx, fmpz_mod_mpoly_ctx

D=(1,-27,225,-825,1485,-1287,429)

def synthetic(a):
    P=[0]*6; P[5]=429
    for i in range(4,-1,-1):
        P[i]=D[i+1]+a*P[i+1]
    return P

def first(P,r,u):
    H=1+r*r-4*r; g=-r*(1+r)
    W=3*g**4*H-4*(1+r)*g**3*H**2+6*r*g*g*H**3
    f=sum(c*u**j*((2*r-1)*r**j-r**3*(2-r)) for j,c in enumerate(P))
    v=sum(c*u**j*((2*r-1)*g**j*H**(5-j)-W) for j,c in enumerate(P))
    return f,v

def guard(r):
    return r**15*(r-1)**17*(2*r-1)**10*(r-2)**5

ZZ=fmpz_mpoly_ctx.get(("a","r","u"))
a,r,u=ZZ.gens()
f,v=first(synthetic(a),r,u)
R=f.resultant(v,"u")
R0,Z=divmod(R,guard(r))
assert R.degrees()==(25,85,0) and Z.is_zero() and R0.degrees()==(25,38,0)
assert R==R0*guard(r)
print("universal integer factor exact: r^15 (r-1)^17 (2r-1)^10 (r-2)^5; residual degree 38")

def evaluate(poly,x,p):
    v=0
    for c in reversed(poly):
        v=(v*x+c)%p
    return v

def trim(f):
    while f and not f[-1]:
        f.pop()
    return f

def div(f,g,p):
    f=trim(list(f));q=[0]*max(0,len(f)-len(g)+1)
    while len(f)>=len(g):
        k=len(f)-len(g);s=f[-1]*pow(g[-1],-1,p)%p
        q[k]=s
        for j,b in enumerate(g):
            f[j+k]=(f[j+k]-s*b)%p
        trim(f)
    return trim(q),f

def gcd(f,g,p):
    f,g=list(f),list(g)
    while g:
        f,g=g,div(f,g,p)[1]
    return f

def euclid_res(f,g,p):
    v=1
    while len(g)>1:
        m,n=len(f)-1,len(g)-1
        if m*n%2:
            v=-v
        h=div(f,g,p)[1]
        if not h:
            return 0
        v=v*pow(g[-1],m-(len(h)-1),p)%p
        f,g=g,h
    return v*pow(g[0],len(f)-1,p)%p

def newton(pairs,p):
    f=[];basis=[1]
    for r,v in pairs:
        c=(v-evaluate(f,r,p))*pow(evaluate(basis,r,p),-1,p)%p
        if len(f)<len(basis):
            f.extend([0]*(len(basis)-len(f)))
        for i,b in enumerate(basis):
            f[i]=(f[i]+c*b)%p
        basis=[((basis[i-1] if i else 0)-r*(basis[i] if i<len(basis) else 0))%p
               for i in range(len(basis)+1)]
    return trim(f)

def modular_scout(P,a,p):
    # Independent scalar evaluation in r; coefficients in u are built by
    # small univariate arithmetic. No FLINT polynomial from the fibre is read.
    def add(A,B):
        out=[0]*max(len(A),len(B))
        for i,b in enumerate(A):
            out[i]=b
        for i,b in enumerate(B):
            out[i]=(out[i]+b)%p
        return trim(out)
    def sc(c,A):
        return trim([c*x%p for x in A])
    def mul(A,B):
        if not A or not B:
            return []
        s=[0]*(len(A)+len(B)-1)
        for i,c in enumerate(A):
            if c:
                for j,b in enumerate(B):
                    s[i+j]+=c*b
        return trim([z%p for z in s])
    def shift(k,A):
        return [0]*k+A if A else []
    def poly_sum(X):
        out=[]
        for x in X:
            out=add(out,x)
        return out
    def times_linear(F,A,B):
        out=[[] for _ in range(len(F)+1)]
        for j,c in enumerate(F):
            out[j]=add(out[j],mul(c,A))
            out[j+1]=add(out[j+1],mul(c,B))
        return out

    def scalar(r):
        H=(1+r*r-4*r)%p;g=(-r*(1+r))%p
        A=((1+r)*H+g)%p; B=(r*H+(1+r)*g)%p
        W=(3*g**4*H-4*(1+r)*g**3*H**2+6*r*g*g*H**3)%p
        f=[c*((2*r-1)*r**j-r**3*(2-r))%p for j,c in enumerate(P)]
        f2=[c*((2*r-1)*g**j*H**(5-j)-W)%p for j,c in enumerate(P)]
        DT=sc(7,[2*a**3*H%p,-3*a*a*A%p,5*a*B%p,-10*r*g%p])
        NT=sc(a,[10*a**3*H%p,-14*a*a*A%p,21*a*B%p,-35*r*g%p])
        M=[[1]]
        for S,T in (([0,p-1],[1]),([0,-r%p],[1]),([0,-g%p],[H]),(sc(-1,NT),DT)):
            M=times_linear(M,S,T)
        C=sc(r*g,shift(3,NT))
        X0=sc(H*P[0],DT); X1=sc(P[5],C)
        L=sc(H,mul(C,DT))
        J=[ [] for _ in range(7)]
        for j in range(6):
            w=sc(P[j],L)
            if j<len(M):
                w=add(w,sc(-1,mul(M[j],X0)))
            if j:
                w=add(w,sc(-1,mul(M[j-1],X1)))
            J[j+1]=sc(pow(j+1,-1,p),w)
        assert not J[6]
        J=J[:6]
        U=[P[k]%p for k in range(6)]
        V=[P[k]*pow(r,k,p)%p for k in range(6)]
        ju=poly_sum(shift(k,j) for k,j in enumerate(J))
        jv=poly_sum(sc(pow(r,k,p),shift(k,j)) for k,j in enumerate(J))
        ns=[[1]];ds=[[1]]
        for _ in range(5):
            ns.append(mul(ns[-1],NT));ds.append(mul(ds[-1],DT))
        common=[mul(ns[k],ds[5-k]) for k in range(6)]
        jtc=poly_sum(mul(j,common[k]) for k,j in enumerate(J))
        ptc=poly_sum(sc(c,common[k]) for k,c in enumerate(P))
        p1=sc(r-1,shift(1,mul(DT,mul(jtc,mul(U,V)))))
        p2=mul(ptc,add(mul(mul(ju,V),add(NT,sc(-r,shift(1,DT)))),
                       mul(mul(jv,U),add(shift(1,DT),sc(-1,NT)))))
        f4=add(p1,p2)
        assert len(f4)<=42
        return trim(f),trim(f2),f4

    rs=[];ss=[];check=[]
    for r in range(p):
        f,g,h=scalar(r)
        if len(rs)<86 and len(f)==len(g)==6:
            rs.append((r,euclid_res(f,g,p)))
        if len(f)==6 and len(h)==42:
            val=euclid_res(f,h,p)
            if len(ss)<427:
                ss.append((r,val))
            else:
                check.append((r,val))
        if len(check)==3 and len(rs)==86:
            break
    assert len(ss)==427 and len(rs)==86 and len(check)==3
    R=newton(rs,p);S=newton(ss,p)
    assert all(evaluate(S,r,p)==v for r,v in check)
    return R,S

def flint_scout(P,a,p):
    ctx=fmpz_mod_mpoly_ctx.get(("r","u","x"),modulus=p)
    r,u,x=ctx.gens()
    f,g0=first(P,r,u)
    H=1+r*r-4*r;g=-r*(1+r)
    A=(1+r)*H+g;B=r*H+(1+r)*g
    F3=2*a**3*H-3*a*a*A*u+5*a*B*u*u-10*r*g*u**3
    DT=7*F3
    NT=a*(10*a**3*H-14*a*a*A*u+21*a*B*u*u-35*r*g*u**3)
    M=(x-u)*(x-r*u)*(H*x-g*u)*(DT*x-NT)
    C=r*g*u**3*NT
    W=C*H*DT*sum(c*x**i for i,c in enumerate(P))-M*(C*P[-1]*x+H*DT*P[0])
    assert W.degrees()[2]<=4
    J=[ctx.constant(0) for _ in range(6)]
    for (i,j,k),c in W.to_dict().items():
        J[k+1]+=int(c)*pow(k+1,-1,p)*r**i*u**j

    def at(coeff,y):
        return sum(c*y**j for j,c in enumerate(coeff))
    U,V=at(P,u),at(P,r*u)
    ju,jv=at(J,u),at(J,r*u)
    jt=sum(c*NT**j*DT**(5-j) for j,c in enumerate(J))
    pt=sum(c*NT**j*DT**(5-j) for j,c in enumerate(P))
    F4=jt*U*V*(r*u-u)*DT+pt*(ju*V*(NT-DT*r*u)+jv*U*(DT*u-NT))
    assert F4.degrees()[:2]==(36,41)
    RF=f.resultant(g0,"u")
    SF=f.resultant(F4,"u")
    Q,err=divmod(RF,guard(r))
    assert err.is_zero() and Q.gcd(SF).is_one() and Q.gcd(3*r*r-7*r+3).is_one()
    def coeff(F):
        assert F.degrees()[1:]==(0,0)
        tab=F.to_dict()
        return [int(tab.get((i,0,0),0)) for i in range(F.degrees()[0]+1)]
    return coeff(RF),coeff(SF),coeff(guard(r))

mode=argv[1] if len(argv)>1 else "flint"
assert mode in ("flint","both")
for p in (1237,1361,202751,202987):
    assert all(p%d for d in range(2,isqrt(p)+1))
    assert (2*3*5*7*429)%p
    roots=[a for a in range(p) if evaluate(D,a,p)==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    L=[];S=[]
    for a in roots:
        P=[c%p for c in synthetic(a)]
        rf,sf,guard_poly=flint_scout(P,a,p)
        if mode=="both":
            rp,sp=modular_scout(P,a,p)
            assert rp==rf and sp==sf
        r0,err=div(rf,guard_poly,p)
        assert not err and len(rf)==86 and len(r0)==39 and len(sf)==392
        assert len(gcd(r0,sf,p))==1 and len(gcd(r0,[3,(-7)%p,3],p))==1
        L.append(r0[-1]);S.append(sf[-1])
    print(f"{p}: six full R0 degree 38, contact degree 391, both gcds 1; leading products {prod(L)%p}, {prod(S)%p}")
