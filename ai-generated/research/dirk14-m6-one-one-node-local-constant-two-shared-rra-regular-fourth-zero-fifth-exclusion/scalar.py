#!/usr/bin/env python3
"""RRA dynamic regular-fourth projection with retained golden-ratio fibre."""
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
    assert p>166 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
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
    gold=X*X-3*X+1
    removed=X**24*(X+1)**8*(X-2)*(2*X-1)*gold
    A=[P(a) for a in coeffs]
    assert len(A)==6 and max(c.degree() for c in A)==12 and removed.degree()==36
    n=162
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
        assert rem.is_zero() and f.degree()==126 and f*removed==q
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

    def fixed_ctx(f):
        md=fmpz_mod_poly_ctx(p)([int(c) for c in f])
        assert md.is_irreducible()
        K=fq_default_poly_ctx(modulus=md)
        assert [int(c) for c in K.base_field().modulus()]==[int(c) for c in f]
        return K
    hsh=sha256()
    total=Counter()
    gd_total=0
    for zmark,s in permutations(grid,2):
        z_inv=inv(zmark);m_s=s*z_inv%p
        W0=O
        missing=tuple(d*z_inv%p for d in grid if d not in (zmark,s))
        for d in missing:W0*=X-d
        assert W0.degree()==4
        coeff=[int(c) for c in W0]
        B,U,V,Wa,Wb=build(P,inv,coeff)
        assert len(B)==7 and max(u.degree() for u in B)==18 and len(V)==2
        E=project(A,B)
        hsh.update((str(zmark)+","+str(s)+":"+repr(tuple(map(int,E)))+"\n").encode())
        bad=guard*Wa*Wb*V[1]*(m_s*G-H)*(m_s*G-X*H)*A[-1]*B[-1]
        assert gold.gcd(bad).degree()==0 and E.gcd(gold).degree()==0
        # Retain both actual J=0 ratio phases. Only the forbidden old mark
        # is divided out of each clock polynomial, then pad the cofactors.
        gl,gfac=gold.factor()
        gr=P([int(gl)]);gc=0
        for gf,gk in gfac:
            assert gk==1
            gr*=gf
            L=fixed_ctx(gf)
            Xt,z0,o=L([0,1]),L([])[0],L([1])[0]
            t=L.base_field().gen()
            def atg(q):return L([int(c) for c in q])(t)
            assert atg(gold)==z0 and atg(bad)!=z0
            zeta=atg(G)/atg(H)
            AA=L([atg(c) for c in A]);BB=L([atg(c) for c in B])
            assert AA.degree()==5 and BB.degree()==6
            f0,rm=divmod(AA,Xt-zeta);assert rm.is_zero()
            f1,rm=divmod(BB,Xt-zeta);assert rm.is_zero()
            assert f0.degree()==4 and f1.degree()==5 and f0.gcd(f1).degree()==0
            if direct:
                cols=[[f0[i-j] if 0<=i-j<=4 else z0 for i in range(9)] for j in range(5)]
                cols+=[[f1[i-j] if 0<=i-j<=5 else z0 for i in range(9)] for j in range(4)]
                assert det([list(row) for row in zip(*cols)],z0,o)!=z0
            gc+=gf.degree()
        assert gr==gold and gc==2
        gd_total+=gc
        assert E.gcd(bad).degree()==0 and E.gcd(E.derivative()).degree()==0
        lead,fac=E.factor()
        assert int(lead)==int(E[126]) and int(lead)!=0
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
            a,b0,z=one,r,-r*(r+1)/(r*r-4*r+1)
            s0=m_s*z
            old=(a,b0,z,m,s0,zero)
            assert all(t!=w for i,t in enumerate(old) for w in old[:i])
            W=Oe
            for dt in missing:W*=T-dt*z
            assert W(a)*W(b0)*W(m)!=zero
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
            F,J=phi(a)*W(b0),phi(b0)*W(a)
            assert F*J*(J-F)!=zero
            th=(J*b0-F*a)/(J-F)
            v=W(a)*(T-th);u=phi(a)*(a-th)*W
            assert v(a)*v(b0)*v(m)!=zero and u(a)==phi(a)*v(a) and u(b0)==phi(b0)*v(b0)
            w=u(m)/v(m)
            assert w!=zero
            Vu=K([er(t) for t in V]);Uu=K([er(t) for t in U])
            assert all(Vu(t)!=zero and Uu(t)*v(t)==u(t)*Vu(t) for t in (a,b0,m))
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
            F0=T*(T-a)*(T-b0)*(T-m)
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
        assert rec==E and case=={"early":126,"nonzero-pure-fifth":68,"both-sixths":58},(p,zmark,s,rec==E,case)
        total.update(case)
    assert gd_total==60 and total=={"early":3780,"nonzero-pure-fifth":2040,"both-sixths":1740}
    print(p,"30 full degree-126 projections",hsh.hexdigest())
    print("60 golden-ratio (4,5) cofactor tests; 3780 linear fourth phases; 2040 pure-fifth and 1740 of each sixth type reject")
