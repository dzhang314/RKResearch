#!/usr/bin/env python3
"""Complete regular-fourth projection; literal new marked or regular sixth."""
from ast import literal_eval
from collections import Counter
from hashlib import sha256
from itertools import permutations
from math import isqrt
from pathlib import Path
from sys import argv
from flint import nmod_poly,nmod_mat,fmpz_mod_poly_ctx,fq_default_poly_ctx
from regular_build import build

assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
coeffs=literal_eval(Path(__file__).with_name("coefficients.txt").read_text())
D=(1,-27,225,-825,1485,-1287,429)
for p in (202751,202987):
    assert p>153 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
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
    removed=X**21*(X+1)**7*M**4*(X-2)*(2*X-1)
    A=[P(a) for a in coeffs]
    assert len(A)==6 and max(c.degree() for c in A)==12 and removed.degree()==38
    n=152
    if direct:
        vandinv=nmod_mat([[pow(t,j,p) for j in range(n+1)] for t in range(n+1)],p).inv()
    def project(A,B):
        assert len(A)==6 and len(B)==7
        assert 6*max(t.degree() for t in A)+5*max(t.degree() for t in B)<=n
        def evaldet(t):
            a=[int(u(t)) for u in A];b=[int(u(t)) for u in B]
            if not direct and a[-1] and b[-1]:
                return int(P(a).resultant(P(b)))
            matrix=[([0]*j+a[::-1]+[0]*(5-j)) for j in range(6)]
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
        assert rem.is_zero() and f.degree()==114 and f*removed==q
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

    hsh=sha256()
    total=Counter()
    for b,s in permutations(grid,2):
        b_inv=inv(b);m_s=s*b_inv%p
        W0=O
        for d in grid:
            if d not in (b,s):W0*=X-(d*b_inv%p)
        assert W0.degree()==4
        coeff=[int(c) for c in W0]
        B,U,V,Wa,Lz=build(P,inv,coeff)
        assert len(B)==7 and max(u.degree() for u in B)==16 and len(V)==2
        E=project(A,B)
        hsh.update((str(b)+","+str(s)+":"+repr(tuple(map(int,E)))+"\n").encode())
        bad=guard*Wa*Lz*V[1]*(X-m_s)*(G-m_s*H)*A[-1]*B[-1]
        assert E.gcd(bad).degree()==0 and E.gcd(E.derivative()).degree()==0
        lead,fac=E.factor()
        assert int(lead)==int(E[114]) and int(lead)!=0
        md=fmpz_mod_poly_ctx(p)
        rec=P([int(lead)]);case=Counter()
        for f,k in fac:
            assert k==1 and int(f[f.degree()])==1
            rec*=f
            mod=md([int(c) for c in f]);assert mod.is_irreducible()
            K=fq_default_poly_ctx(modulus=mod)
            assert [int(c) for c in K.base_field().modulus()]==[int(c) for c in f]
            T,Oe,Ze=K([0,1]),K([1]),K([])
            zero,one=Ze[0],Oe[0];r=K.base_field().gen()
            def er(g):return K([int(c) for c in g])(r)
            assert er(f)==zero and er(E)==zero and er(bad)!=zero
            d=f.degree()
            case["early"]+=d
            A4=K([er(c) for c in A]);B4=K([er(c) for c in B])
            assert A4.degree()==5 and B4.degree()==6
            common=A4.gcd(B4)
            assert common.degree()==1 and common[1]!=zero
            m=-common[0]/common[1]
            assert A4(m)==zero and B4(m)==zero
            a,b0,z,s0=r,one,-r*(r+1)/(r*r-4*r+1),one*m_s
            old=(a,b0,z,m,s0,zero)
            assert all(t!=w for i,t in enumerate(old) for w in old[:i])
            W=K(coeff)
            assert W(a)*W(z)*W(m)!=zero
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
            F,J=phi(a)*W(z),phi(z)*W(a)
            assert F*J*(J-F)!=zero
            th=(J*z-F*a)/(J-F)
            v=W(a)*(T-th);u=phi(a)*(a-th)*W
            assert v(a)*v(z)*v(m)!=zero and u(a)==phi(a)*v(a) and u(z)==phi(z)*v(z)
            w=u(m)/v(m)
            assert w!=zero
            Vu=K([er(t) for t in V]);Uu=K([er(t) for t in U])
            assert all(Vu(t)!=zero and Uu(t)*v(t)==u(t)*Vu(t) for t in (a,z,m))
            assert p4(m)*(I(phi)(m)-w*(m-ell(m)))+(w-phi(m))*(g(m)-w*l(m))==zero
            J1=h-m*g
            J2=h2-m*h
            ratios=[phi(t) for t in old[:3]]+[w]
            V1=fit(old[:4],[J1(t)/w0 for t,w0 in zip(old[:4],ratios)])
            if V1(zero)!=zero:
                case["nonzero-pure-fifth"]+=d
                continue
            V2=fit(old[:4]+(zero,),[J2(t)/w0 for t,w0 in zip(old[:4],ratios)]+[zero])
            assert J1(s0)*V2(s0)-J2(s0)*V1(s0)!=zero
            F0=T*(T-a)*(T-z)*(T-m)
            j0,rm=divmod(J1*v-u*V1,F0)
            assert rm.is_zero()
            j1,rm=divmod(J2*v-u*V2,F0)
            assert rm.is_zero()
            assert j0.degree()==3 and j1.degree()==4 and j0.gcd(j1).degree()==0
            if direct:
                cols=[[j0[i-j] if 0<=i-j<=3 else zero for i in range(7)] for j in range(4)]
                cols+=[[j1[i-j] if 0<=i-j<=4 else zero for i in range(7)] for j in range(3)]
                assert det([list(row) for row in zip(*cols)],zero,one)!=zero
            case["both-sixths"]+=d
        assert rec==E and case=={"early":114,"nonzero-pure-fifth":64,"both-sixths":50}
        total.update(case)
    assert total=={"early":3420,"nonzero-pure-fifth":1920,"both-sixths":1500}
    print(p,"30 full degree-114 projections",hsh.hexdigest())
    print("3420 linear fourth residues; 1920 pure-fifth rejects; 1500 new-mark and 1500 full (3,4) regular-sixth rejects")
