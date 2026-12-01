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
        assert A.degree()==5 and not HH.is_zero()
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
    from itertools import permutations
    # M already gives K3(x)(x-s).
    T=[C([0]),C([0])]+[m*pow(j+2,-1,p) for j,m in enumerate(M)]
    items=[]
    for y in (*nodes,s):
        p0=ev(P,y)
        items.append([p0,y*p0,y*y*p0,ev(T,y)])
    out=C([0])
    for toss in permutations(range(4)):
        sign=(-1)**sum(toss[i]>toss[j] for i in range(4) for j in range(i+1,4))
        v=C([1])
        for i in range(4):v*=items[i][toss[i]]
        out+=sign*v
    J,rr=divmod(out,K3);assert rr.is_zero() and J.degree()<=5
    G=F.gcd(J)
    return (F,J,G)

def padded(C,K,f,g):
    f=[f[i] for i in range(5,-1,-1)]
    g=[g[i] for i in range(5,-1,-1)]
    A=[[K(0) for _ in range(10)] for _ in range(10)]
    for i in range(5):A[i][i:i+6]=f
    for i in range(5):A[5+i][i:i+6]=g
    for i in range(10):
        j=next((j for j in range(i,10) if not A[j][i].is_zero()),None)
        if j is None:return False
        if i!=j:A[i],A[j]=A[j],A[i]
        for j in range(i+1,10):
            q=A[j][i]/A[i][i]
            if not q.is_zero():
                for k in range(i,10):A[j][k]-=q*A[i][k]
    return True

for p in (1237,1361,202751,202987):
    assert all(p%d for d in range(2,isqrt(p)+1)) and (2*3*5*7*429)%p
    num=0;polar_fails=0
    grid=[a for a in range(p) if ev(D,a)%p==0]
    assert len(grid)==6 and 0 not in grid and 1 not in grid
    for a in grid:
        deg=0
        for K,C,P,nodes in first_fibre(a,p):
            deg+=K.degree()
            f,j,g=fourth(K,C,P,nodes,p)
            assert f.degree()==5 and j.degree()<=5
            assert g.is_one() and padded(C,K,f,j)
            u,v,z=nodes;x=C.gen()
            hp=x*(x-u)*(x-v)*(x-z)
            j4=C([K(0)]+[hp[i]*pow(i+1,-1,p) for i in range(5)])
            U,V=ev(P,u),ev(P,v)
            assert not (U*V*(v-u)).is_zero()
            numerator=(v-a)*j4(u)*V+(a-u)*j4(v)*U
            linear=j4(u)/U+(a-u)*(j4(v)/V-j4(u)/U)/(v-u)
            assert linear*(v-u)*U*V==numerator
            polar_fails+=int(numerator.is_zero())
            num+=1
        assert deg==38
    assert polar_fails=={1237:0,1361:2,202751:0,202987:0}[p]
    print(p,num,"full ratio components; padded (5,5) and Euclidean gcd pass; polar check zero residues",polar_fails,flush=True)
