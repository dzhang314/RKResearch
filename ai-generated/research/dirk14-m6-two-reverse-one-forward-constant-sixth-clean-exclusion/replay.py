#!/usr/bin/env python3
"""Sixth-clean exact residue pencil and independent resultant coefficients."""
from math import isqrt,prod
from sys import argv
D=(1,-27,225,-825,1485,-1287,429)

def trim(f):
    while f and not f[-1]: f.pop()
    return f

def evalp(f,r,p):
    acc=0
    for c in f[::-1]:
        acc=(acc*r+c)%p
    return acc

def scale(c,f,p):
    return trim([c*y%p for y in f])

def add(f,g,p):
    u=[0]*max(len(f),len(g))
    for i,c in enumerate(f):
        u[i]=c
    for i,c in enumerate(g):
        u[i]=(u[i]+c)%p
    return trim(u)

def mul(f,g,p):
    if not f or not g:
        return []
    u=[0]*(len(f)+len(g)-1)
    for i,c in enumerate(f):
        for j,b in enumerate(g):
            u[i+j]+=c*b
    return trim([x%p for x in u])

def power(f,n,p):
    g=[1]
    for _ in range(n):
        g=mul(g,f,p)
    return g

def div(f,g,p):
    f=trim([b%p for b in f]);q=[0]*max(0,len(f)-len(g)+1)
    while len(f)>=len(g):
        k=len(f)-len(g);q[k]=b=f[-1]*pow(g[-1],-1,p)%p
        for j,c in enumerate(g):
            f[j+k]=(f[j+k]-b*c)%p
        trim(f)
    return trim(q),f

def gcd(f,g,p):
    while g:
        f,g=g,div(f,g,p)[1]
    return f

def Jx(f,t,p):
    return sum(c*pow(t,j+2,p)*pow(j+2,-1,p) for j,c in enumerate(f))%p

def fixed_P_U(a,roots,p):
    P,err=div(D,[(-a)%p,1],p)
    assert not err and len(P)==6
    T=Jx(P,a,p)
    U=[]; ds=[]
    for b in roots:
        if b==a:
            continue
        B,err=div(P,[(-b)%p,1],p)
        assert not err and len(B)==5
        d=(Jx(B,a,p)-T*pow(a-b,-1,p))%p
        assert d
        L=[1]; base=1
        for t in roots:
            if t not in (a,b):
                L=mul(L,[(-t)%p,1],p)
                base=base*(b-t)%p
        U=add(U,scale(-pow(d*base,-1,p),L,p),p)
        ds.append(d)
    assert len(U)<=5
    for b,d in zip((b for b in roots if b!=a),ds):
        assert evalp(U,b,p)*d%p==p-1
    U=U+[0]*(5-len(U))
    return P,U,ds

def determinant(F,p):
    F=[[x%p for x in row] for row in F]
    d=1
    for i in range(len(F)):
        k=next((j for j in range(i,len(F)) if F[j][i]),None)
        if k is None:
            return 0
        if k!=i:
            F[k],F[i]=F[i],F[k];d=-d
        v=F[i][i];d=d*v%p
        inv=pow(v,-1,p)
        for k in range(i+1,len(F)):
            s=F[k][i]*inv%p
            if s:
                for l in range(i,len(F)):
                    F[k][l]=(F[k][l]-s*F[i][l])%p
    return d%p

def sylvester(F,G,p):
    n,m=len(F)-1,len(G)-1
    M=[[0]*(n+m) for _ in range(n+m)]
    for i in range(m):
        M[i][i:i+n+1]=F[::-1]
    for i in range(n):
        M[m+i][i:i+m+1]=G[::-1]
    return determinant(M,p)

def interp(vals,p):
    vals=list(vals);out=[0]*len(vals);B=[1];fact=1
    for i in range(len(out)):
        z=vals[0]*pow(fact,-1,p)%p
        for j,c in enumerate(B):
            out[j]=(out[j]+z*c)%p
        vals=[(v-u)%p for u,v in zip(vals,vals[1:])]
        B=mul(B,[(-i)%p,1],p);fact=fact*(i+1)%p
    return trim(out)

def plain(P,U,p):
    def coefficients(r):
        H=(r*r-4*r+1)%p;g=(-r*(1+r))%p
        W=(3*g**4*H-4*(1+r)*g**3*H**2+6*r*g*g*H**3)%p
        F=[c*((2*r-1)*r**j-r**3*(2-r))%p for j,c in enumerate(P)]
        B=[c*((2*r-1)*g**j*H**(5-j)-W)%p for j,c in enumerate(P)]
        row0=[P,U,[0]+U]
        row1=[[c*pow(r,j,p)%p for j,c in enumerate(V)] for V in row0]
        row2=[[c*pow(g,j,p)*pow(H,5-j,p)%p for j,c in enumerate(V)] for V in row0]
        Z=[]
        for i,j,k,s in [(0,1,2,1),(1,2,0,1),(2,0,1,1),(0,2,1,-1),(1,0,2,-1),(2,1,0,-1)]:
            Z=add(Z,scale(s,mul(row0[i],mul(row1[j],row2[k],p),p),p),p)
        assert len(Z)<=13
        return F,B,Z+[0]*(13-len(Z))
    l1=[];l2=[]
    for r in range(148):
        A,B,S=coefficients(r)
        if r<86:
            l1.append(sylvester(A,B,p))
        l2.append(sylvester(A,S,p))
    R,S=interp(l1,p),interp(l2,p)
    for r in (149,150,156):
        f,b,h=coefficients(r)
        assert evalp(R,r,p)==sylvester(f,b,p)
        assert evalp(S,r,p)==sylvester(f,h,p)
    return R,S

def flint(P,U,p):
    from flint import fmpz_mod_mpoly_ctx
    C=fmpz_mod_mpoly_ctx.get(("r","u"),modulus=p);r,u=C.gens()
    H=1+r*r-4*r;g=-r*(1+r)
    W=3*g**4*H-4*(1+r)*g**3*H**2+6*r*g*g*H**3
    F1=sum(x*u**i*((2*r-1)*r**i-r**3*(2-r)) for i,x in enumerate(P))
    F2=sum(x*u**i*((2*r-1)*g**i*H**(5-i)-W) for i,x in enumerate(P))
    def ev(F,s):
        return sum(x*s**i for i,x in enumerate(F))
    def third(F):
        return sum(x*(g*u)**i*H**(5-i) for i,x in enumerate(F))
    P0,P1,P2=ev(P,u),ev(P,r*u),third(P)
    U0,U1,U2=ev(U,u),ev(U,r*u),third(U)
    V0,V1,V2=u*U0,r*u*U1,third([0]+U)
    F=P0*(U1*V2-V1*U2)-U0*(P1*V2-V1*P2)+V0*(P1*U2-U1*P2)
    assert F.degrees()==(15,12)
    R,S=F1.resultant(F2,"u"),F1.resultant(F,"u")
    R0,err=divmod(R,r**15*(r-1)**17*(2*r-1)**10*(r-2)**5)
    assert err.is_zero() and R0.gcd(S).is_one()
    def coeff(f):
        assert f.degrees()[1]==0
        d=f.to_dict()
        return [int(d.get((i,0),0)) for i in range(f.degrees()[0]+1)]
    return coeff(R),coeff(S)

mode=argv[1] if len(argv)>1 else "plain"
assert mode in ("plain","flint","both")
for p in (1237,1361,202751,202987):
    assert all(p%d for d in range(2,isqrt(p)+1))
    assert (2*3*5*7*429)%p
    roots=[a for a in range(p) if evalp(D,a,p)==0]
    assert len(roots)==6 and 0 not in roots and 1 not in roots
    guard=[1]
    for F,n in (([0,1],15),([p-1,1],17),([p-1,2],10),([p-2,1],5)):
        guard=mul(guard,power(F,n,p),p)
    ds=[]; rl=[]; sl=[]
    for a in roots:
        P,U,dd=fixed_P_U(a,roots,p)
        ds.extend(dd)
        if mode!="flint":
            R,S=plain(P,U,p)
        if mode!="plain":
            rr,ss=flint(P,U,p)
            if mode=="both":
                assert rr==R and ss==S
            R,S=rr,ss
        R0,r=div(R,guard,p)
        assert not r and len(R0)==39 and len(S)==136
        assert len(gcd(R0,S,p))==1
        rl.append(R0[-1]);sl.append(S[-1])
    assert len(ds)==30
    print(f"{p}: 30 inverse-residue guards and 6 coprime degree-38/135 pairs; products {prod(ds)%p}, {prod(rl)%p}, {prod(sl)%p}")
