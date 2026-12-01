#!/usr/bin/env python3
"""RRR marked fourth, actual pure fifth: full scale/clock and sixth tests."""
from ast import literal_eval
from collections import Counter
from hashlib import sha256
from itertools import permutations
from math import isqrt
from pathlib import Path
from sys import argv
from flint import nmod_poly,nmod_mat,fmpz_mod_poly_ctx,fq_default_poly_ctx

assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
coeffs=literal_eval(Path(__file__).with_name("coefficients.txt").read_text())
D=(1,-27,225,-825,1485,-1287,429)
for p in (202751,202987):
    assert p>82 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    P=lambda a=():nmod_poly(list(a),p)
    X,O,Z=P((0,1)),P((1,)),P()
    inv=lambda t:pow(int(t)%p,-1,p)
    Dp=P(D)
    grid=tuple(t for t in range(p) if int(Dp(t))==0)
    assert len(grid)==6 and 0 not in grid and 1 not in grid and {(1-t)%p for t in grid}==set(grid)
    rebuild=429*O
    for t in grid:rebuild*=X-t
    assert rebuild==Dp
    H=1+X*X-4*X;G=-X*(1+X);M=5*X*X-14*X+5
    guard=X*(X-1)*(X-2)*(2*X-1)*(X+1)*H*M
    removed=X**16*(X+1)**4
    A=[P(a) for a in coeffs]
    assert len(A)==6 and max(c.degree() for c in A)==12 and removed.degree()==20
    n=78
    if direct:
        vandinv=nmod_mat([[pow(t,j,p) for j in range(n+1)] for t in range(n+1)],p).inv()
    def project(A,B):
        assert len(A)==6 and len(B)==5
        assert 4*max(t.degree() for t in A)+5*max(t.degree() for t in B)<=n
        def evaldet(t):
            a=[int(u(t)) for u in A];b=[int(u(t)) for u in B]
            if not direct and a[-1] and b[-1]:
                return int(P(a).resultant(P(b)))
            matrix=[([0]*j+a[::-1]+[0]*(3-j)) for j in range(4)]
            matrix+=[([0]*j+b[::-1]+[0]*(4-j)) for j in range(5)]
            return int(nmod_mat(matrix,p).det())
        vals=[evaldet(t) for t in range(n+1)]
        if direct:
            sol=vandinv*nmod_mat([[v] for v in vals],p)
            q=P([int(sol[j,0]) for j in range(n+1)])
        else:
            q=Z;k=O
            for i in range(n+1):
                q+=k*vals[0]
                k=k*(X-i)*inv(i+1)
                vals=[(u-v)%p for u,v in zip(vals[1:],vals)]
        assert q.degree()==n and all(int(q(t))==evaldet(t) for t in range(n+1,n+5))
        f,rem=divmod(q,removed)
        assert rem.is_zero() and f.degree()==58 and f*removed==q
        return f

    def det(A,zero,one):
        n=len(A);out=one
        for i in range(n):
            j=next((k for k in range(i,n) if A[k][i]!=zero),None)
            if j is None:return zero
            if i!=j:A[i],A[j]=A[j],A[i];out=-out
            a=A[i][i];out*=a
            for j in range(i+1,n):
                u=A[j][i]/a
                for k in range(i+1,n):A[j][k]-=u*A[i][k]
        return out

    T=X*X-X+1
    kv=[(X-2)*(X-1)**2*(2*X-1)*(X*X+8*X+1),3*X*(X-1)**2*(X+1)*T,
        2*X*X*(X+1)**2*T,3*X**3*(X+1)**3,12*X**4*(X+1)**2]
    hsh=sha256();count=0
    for s0,s1 in permutations(grid,2):
        missing=tuple(d for d in grid if d not in (s0,s1))
        W=O
        for t in missing:W*=X-t
        B=[int(W[j])*pow(s0,j,p)*kv[j] for j in reversed(range(5))]
        E=project(A,B)
        hsh.update((str(s0)+","+str(s1)+":"+repr(tuple(map(int,E)))+"\n").encode())
        bad=guard*A[-1]*B[-1]
        assert E.gcd(bad).degree()==0
        lead,fac=E.factor()
        assert int(lead)==int(E[58]) and int(lead)!=0
        md=fmpz_mod_poly_ctx(p)
        rec=P([int(lead)]);case=Counter()
        for f,k in fac:
            assert k>=1 and int(f[f.degree()])==1
            rec*=f**k
            mod=md([int(c) for c in f]);assert mod.is_irreducible()
            K=fq_default_poly_ctx(modulus=mod)
            assert [int(c) for c in K.base_field().modulus()]==[int(c) for c in f]
            T,Oe,Ze=K([0,1]),K([1]),K([])
            zero,one=Ze[0],Oe[0];r=K.base_field().gen()
            def er(g):return K([int(c) for c in g])(r)
            assert er(f)==zero and er(E)==zero and er(bad)!=zero
            d=f.degree()*k
            A4=K([er(c) for c in A]);B4=K([er(c) for c in B])
            assert A4.degree()==5 and B4.degree()==4
            common=A4.gcd(B4)
            assert common.degree()==1 and common[1]!=zero
            m=-common[0]/common[1]
            assert A4(m)==zero and B4(m)==zero
            a,b0,z=one,r,-r*(r+1)/(r*r-4*r+1)
            assert m!=zero
            scale=s0/m
            newmark=s1/scale
            old=(a,b0,z,m,newmark,zero)
            assert all(t!=w for i,t in enumerate(old) for w in old[:i])
            W=Oe
            for v0 in missing: W*=T-v0/scale
            assert W(a)*W(b0)*W(z)!=zero
            I=lambda f:K([0]+[u/(one*(i+1)) for i,u in enumerate(f)])
            def fit(rows,ys):
                if direct:
                    out=Ze
                    for j,t in enumerate(rows):
                        l=Oe
                        for k,w in enumerate(rows):
                            if j!=k:l*=(T-w)/(t-w)
                        out+=l*ys[j]
                else:
                    co=list(ys)
                    for j in range(1,len(rows)):
                        for k in range(len(rows)-1,j-1,-1):
                            co[k]=(co[k]-co[k-1])/(rows[k]-rows[k-j])
                    out=Ze
                    for x,c in reversed(tuple(zip(rows,co))):out=out*(T-x)+c
                assert all(out(t)==u for t,u in zip(rows,ys))
                return out
            p3=T*(T-a)*(T-b0)
            h3=(T-a)*(T-b0)*(T-z)
            p4=T*h3
            phi,px=I(p3),I(T*p3)
            assert all(phi(t)!=zero for t in old[:3])
            ell=fit(old[:2],[px(t)/phi(t) for t in old[:2]])
            assert px(z)==ell(z)*phi(z)
            l=ell-z
            g,h,h2=I(p4),I(T*p4),I(T*T*p4)
            A2=fit(old[:3],[h(t)/phi(t) for t in old[:3]])
            Qx,rm=divmod(A2-T*l-(A2(0)-T*l(0))*h3/h3(0),T);assert rm.is_zero()
            Ux,rm=divmod(h-T*g,T**3);assert rm.is_zero()
            assert Qx(m)*Ux(m)!=zero
            w=m*m*Ux(m)/Qx(m)
            F,J=phi(a)*W(b0),phi(b0)*W(a)
            assert F*J*(J-F)!=zero
            th=(J*b0-F*a)/(J-F)
            v=W(a)*(T-th);u=phi(a)*(a-th)*W
            assert all(v(t)!=zero and u(t)==phi(t)*v(t) for t in old[:3])
            assert p4(m)*(I(phi)(m)-w*(m-ell(m)))+(w-phi(m))*(g(m)-w*l(m))==zero
            J1=h-m*g
            J2=h2-m*h
            ratios=[phi(t) for t in old[:3]]+[w]
            V1=fit(old[:4],[J1(t)/w0 for t,w0 in zip(old[:4],ratios)])
            assert V1(0)==zero
            V2=fit(old[:4]+(zero,),[J2(t)/w0 for t,w0 in zip(old[:4],ratios)]+[zero])
            assert J1(newmark)*V2(newmark)-J2(newmark)*V1(newmark)!=zero
            F0=T*(T-a)*(T-b0)*(T-z)
            j0,rm=divmod(J1*v-u*V1,F0)
            assert rm.is_zero()
            j1,rm=divmod(J2*v-u*V2,F0)
            assert rm.is_zero()
            assert j0.degree()==3 and j1.degree()==4 and j0.gcd(j1).degree()==0
            if direct:
                cols=[[j0[i-j] if 0<=i-j<=3 else zero for i in range(7)] for j in range(4)]
                cols+=[[j1[i-j] if 0<=i-j<=4 else zero for i in range(7)] for j in range(3)]
                assert det([list(row) for row in zip(*cols)],zero,one)!=zero
            count+=d
            case["complete"]+=d
        assert rec==E and case=={"complete":58}
    assert count==1740
    print(p,"30 full degree-58 projections",hsh.hexdigest())
    print("1740 unique true fourth-clock residues: all new-mark and padded (3,4) new-regular sixth tests fail")
