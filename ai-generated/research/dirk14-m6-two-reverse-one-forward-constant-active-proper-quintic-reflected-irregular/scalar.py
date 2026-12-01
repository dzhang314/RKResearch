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

for p in (1237,1361,202751,202987):
    fails=[];num=0
    assert all(p%d for d in range(2,isqrt(p)+1)) and (2*3*5*7*429)%p
    grid=[a for a in range(p) if ev(D,a)%p==0];assert len(grid)==6 and 0 not in grid and 1 not in grid
    for a in grid:
        deg=0
        for K,C,P,nodes in first_fibre(a,p):
            deg+=K.degree()
            u,v,z=nodes;x=C.gen()
            if any(t==K(a) for t in nodes):
                fails.append((a,K.degree(),"repeat"));continue
            fc,h,g=fourth(K,C,P,nodes,p)
            if fc(a).is_zero():fails.append((a,K.degree(),"regular fourth"))
            W=C([K(0)])
            for t in nodes:
                f=x*(x-a);d=t*(t-a)
                for o in nodes:
                    if o!=t:f*=x-o;d*=t-o
                W+=f*ev(P,t)/d
            assert W(a).is_zero() and W(0).is_zero()
            assert [W(t) for t in nodes]==[ev(P,t) for t in nodes]
            J=C([K(0)]+[W[i]*pow(i+1,-1,p) for i in range(5)])
            if J(a).is_zero():fails.append((a,K.degree(),"clean fourth"))
            def integrated(f):
                return C([K(0)]+[c*pow(j+1,-1,p) for j,c in enumerate(f.coeffs())])
            K3=(x-u)*(x-v)*(x-z)
            D4=K(a)*K3(a)
            assert not D4.is_zero()
            W1=x*K3/D4
            assert W1(a)==K(1) and all(W1(t).is_zero() for t in nodes)
            W3=C([K(0)])
            for t in nodes:
                f=x;d=t
                for o in nodes:
                    if o!=t:f*=x-o;d*=t-o
                W3+=f*ev(P,t)/d
            assert W==W3-W3(a)*W1
            pu,pv,pa=ev(P,u),ev(P,v),ev(P,K(a))
            assert not (pu*pv*pa*(v-u)).is_zero()
            def aff(j):
                return j(u)/pu+(a-u)*(j(v)/pv-j(u)/pu)/(v-u)
            J1=integrated(W1)
            Z0=J(a);Z1=J1(a)-aff(J);Z2=-aff(J1)
            WP=W+pa*W1
            JP=integrated(WP)
            assert [WP(t) for t in (*nodes,K(a))]==[ev(P,t) for t in (*nodes,K(a))]
            direct=JP(a)-pa*aff(JP)
            assert direct==Z0+pa*Z1+pa*pa*Z2
            assert not direct.is_zero()
            # Check the exact conversion from the published homogeneous W_4 gauge.
            scale=K(a)*u*v*z
            assert fc(a)*K3(a)==scale*(v-u)*pu*pv*direct
            num+=1
        assert deg==38
    assert not fails
    print(p,num,"full ratio components; no fixed-clock repeat, isolated fourth zero and regular-amplitude tests both nonzero",flush=True)
