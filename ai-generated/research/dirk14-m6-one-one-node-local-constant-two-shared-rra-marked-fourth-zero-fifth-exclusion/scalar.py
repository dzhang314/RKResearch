#!/usr/bin/env python3
"""Complete RRA marked-fourth pure-fifth phases, using marked third scale."""
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import isqrt
from pathlib import Path
from ast import literal_eval
from sys import argv
from flint import nmod_poly,fq_default_poly_ctx,fmpz_mod_poly_ctx

assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
D=(1,-27,225,-825,1485,-1287,429)
A=literal_eval(Path(__file__).with_name("coefficients.txt").read_text())
for p in (202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    P=lambda x=():nmod_poly(list(x),p)
    X,O,Z=P((0,1)),P((1,)),P()
    H=1+X*X-4*X
    M=5*X*X-14*X+5
    G=-X*(1+X)
    guard=X*(X-1)*(X+1)*(X-2)*(2*X-1)*H*M
    d=P(D)
    grid=tuple(t for t in range(p) if int(d(t))==0)
    assert len(grid)==6 and 0 not in grid and 1 not in grid and {(1-t)%p for t in grid}==set(grid)
    rec=429*O
    for t in grid:rec*=X-t
    assert rec==d
    arr=[P(a) for a in A]

    @lru_cache(None)
    def field(n):
        K=fq_default_poly_ctx(p,n)
        mod=fmpz_mod_poly_ctx(p)(list(map(int,K.base_field().modulus().coeffs())))
        assert mod.degree()==n and mod.is_monic() and mod.is_irreducible()
        return K

    def det(A,z,o):
        n=len(A);out=o
        for i in range(n):
            j=next((j for j in range(i,n) if A[j][i]!=z),None)
            if j is None:return z
            if j!=i:A[i],A[j]=A[j],A[i];out=-out
            out*=A[i][i]
            for j in range(i+1,n):
                t=A[j][i]/A[i][i]
                for k in range(i+1,n):A[j][k]-=t*A[i][k]
        return out

    def syl(f,g,z,o):
        a=[[f[i-j] if 0<=i-j<=4 else z for i in range(9)] for j in range(5)]
        a+=[[g[i-j] if 0<=i-j<=5 else z for i in range(9)] for j in range(4)]
        return det([list(r) for r in zip(*a)],z,o)

    count=0;maxdegree=0
    for z0,s0 in permutations(grid,2):
        mu=s0*pow(z0,-1,p)%p
        E0=sum((a*(mu*G)**j*H**(5-j) for j,a in enumerate(arr)),Z)
        E,e=divmod(E0,X**4*(1+X)**2)
        assert e.is_zero() and E0.degree()==22 and E.degree()==16
        old=guard*(mu*G-H)*(mu*G-X*H)
        assert E.gcd(old).degree()==0
        lead,parts=E.factor()
        assert int(lead)==int(E[16])
        rec=P([int(lead)]);counts=Counter()
        for f,k in parts:
            assert int(f[f.degree()])==1 and fmpz_mod_poly_ctx(p)([int(c) for c in f]).is_irreducible() and k>=1
            rec*=f**k
            counts[f.degree()]+=f.degree()*k
        assert rec==E and sum(counts.values())==16
        for n,wanted in counts.items():
            maxdegree=max(maxdegree,n)
            K=field(n)
            T,Oe,Ze=K([0,1]),K([1]),K([])
            one,zero=Oe[0],Ze[0]
            er=K([int(x) for x in E])
            seen=0
            for r,multiplicity in er.roots():
                assert er(r)==zero and r.frobenius(n)==r
                if any(r.frobenius(j)==r for j in range(1,n) if n%j==0):continue
                seen+=multiplicity
                assert K([int(x) for x in guard])(r)!=zero
                a,bn,z=one,r,-r*(r+1)/(r*r-4*r+1)
                m=mu*z
                old=(a,bn,z)
                assert all(t!=w for j,t in enumerate(old+(m,zero)) for w in (old+(m,zero))[:j])
                W=Oe
                for d0 in grid:
                    if d0 not in (z0,s0):W*=T-d0*z/z0
                assert W(a)*W(bn)!=zero
                I=lambda f:K([0]+[u/(one*(i+1)) for i,u in enumerate(f)])
                def fit(cs,ys):
                    out=Ze
                    for j,t in enumerate(cs):
                        h=Oe
                        for k,w in enumerate(cs):
                            if j!=k:h*=(T-w)/(t-w)
                        out+=ys[j]*h
                    assert all(out(t)==u for t,u in zip(cs,ys))
                    if direct:
                        dd=list(ys)
                        for k in range(1,len(cs)):
                            for j in range(len(cs)-1,k-1,-1):
                                dd[j]=(dd[j]-dd[j-1])/(cs[j]-cs[j-k])
                        out2=Ze
                        for t,u in reversed(tuple(zip(cs,dd))):out2=out2*(T-t)+u
                        assert out==out2
                    return out
                p3=T*(T-a)*(T-bn)
                h3=(T-a)*(T-bn)*(T-z)
                p4=T*h3
                phi,px=I(p3),I(T*p3)
                assert all(phi(t)!=zero for t in old)
                ell=fit(old[:2],[px(t)/phi(t) for t in old[:2]])
                assert px(z)==ell(z)*phi(z)
                l=ell-z
                g,h,h2=I(p4),I(T*p4),I(T*T*p4)
                A2=fit(old,[h(t)/phi(t) for t in old])
                Q,rem=divmod(A2-T*l-(A2(0)-T*l(0))*h3/h3(0),T)
                assert rem.is_zero()
                U,rem=divmod(h-T*g,T**3)
                assert rem.is_zero()
                assert Q(m)*U(m)!=zero
                u=m**2*U(m)/Q(m)
                if direct:
                    e0=p4*I(phi)-phi*g
                    e1=-p4*(T-ell)+g+phi*l
                    e2=-l
                    quintic,rem=divmod(e0*Q**2+e1*T**2*U*Q+e2*T**4*U**2,T**3*h3**2)
                    assert rem.is_zero() and quintic(m)==zero
                    den=6000*r**2*(r-2)**2*(2*r-1)**2*(r*r-4*r+1)*(5*r*r-14*r+5)**2
                    check=K([K(list(c))(r) for c in A])
                    assert den!=zero and check==den*quintic
                assert p4(m)*(I(phi)(m)-u*(m-ell(m)))+(u-phi(m))*(g(m)-u*l(m))==zero
                V1=A2-m*l-(A2(0)-m*l(0))*h3/h3(0)
                ip5=h-m*g
                ixp5=h2-m*h
                assert ip5(m)==u*V1(m) and V1(0)==zero
                assert V1(z)*V1(m)!=zero,(p,z0,s0,n,r)
                V2=fit(old+(m,zero),[ixp5(t)/phi(t) for t in old]+[ixp5(m)/u,zero])
                F,B=phi(a)*W(bn),phi(bn)*W(a)
                assert F*B*(B-F)!=zero
                th=(B*bn-F*a)/(B-F)
                assert (th-a)*(th-bn)!=zero
                # The other mark m need not be off the pole. The stored ratio u
                # is the measured weighted amplitude there, not a T(m) evaluation.
                N=phi(a)*(a-th)*W
                V=W(a)*(T-th)
                assert N(a)==phi(a)*V(a) and N(bn)==phi(bn)*V(bn)
                base=T*(T-a)*(T-bn)
                f,rem=divmod(ip5*V-N*V1,base)
                assert rem.is_zero()
                g,rem=divmod(ixp5*V-N*V2,base)
                assert rem.is_zero()
                assert f.degree()==4 and g.degree()==5 and f.gcd(g).degree()==0
                if direct:assert syl(f,g,zero,one)!=zero
                count+=multiplicity
            assert seen==wanted
    assert count==480 and maxdegree==16
    print(p,"30 full degree-16 eliminants; 480 phases; 960 pure-sixth and 480 full (4,5) weighted-sixth rejects")
