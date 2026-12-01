#!/usr/bin/env python3
"""Actual marked fifth and fourth, with all relative residue embeddings retained."""
from itertools import combinations, permutations
from functools import lru_cache
from math import isqrt, lcm
from sys import argv
from flint import nmod_poly,nmod_mpoly_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx

assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
D=[1,-27,225,-825,1485,-1287,429]
for p in (202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    Dy=nmod_poly(D,p);V=nmod_poly([0,1],p);MF=fmpz_mod_poly_ctx(p)
    grid=[x for x in range(p) if int(Dy(x))==0]
    assert len(grid)==6 and 0 not in grid and 1 not in grid
    W=nmod_poly([429],p)
    for a in grid:W*=V-a
    assert W==Dy

    C=nmod_mpoly_ctx.get(["r","u"],modulus=p);r,u=C.gens()
    H=1+r*r-4*r;g=-r*(1+r)
    Lam=3*g**4-4*(1+r)*g**3*H+6*r*g*g*H*H
    factors=V**9*(V-1)**11*(V-2)**3*(2*V-1)**6
    forbidden=V*(V-1)*(V+1)*(V-2)*(2*V-1)*(1+V*V-4*V)*(3*V*V-7*V+3)
    data={}
    for homes in combinations(grid,3):
        cubic=nmod_poly([1],p)
        for x in homes:cubic*=V-x
        A=sum(int(cubic[j])*((2*r-1)*r**j-r**3*(2-r))*u**j for j in range(4))
        B=sum(int(cubic[j])*((2*r-1)*g**j*H**(4-j)-Lam)*u**j for j in range(4))
        dic=A.resultant(B,"u").to_dict()
        assert all(k[1]==0 for k in dic)
        S=nmod_poly([int(dic.get((j,0),0)) for j in range(40)],p)
        assert S.degree()==39
        S0,rem=divmod(S,factors)
        assert rem.is_zero() and S0.degree()==10 and S0.gcd(forbidden).degree()==0
        leading,fs=S0.factor()
        back=nmod_poly([int(leading)],p)
        for f,m in fs:
            model=MF(list(map(int,f.coeffs())))
            assert model.is_monic() and model.is_irreducible()
            back*=f**m
        assert back==S0 and sum(f.degree()*m for f,m in fs)==10
        data[homes]=(tuple(map(int,cubic.coeffs())),[(tuple(map(int,f.coeffs())),m) for f,m in fs])
    assert len(data)==20
    inv=lambda n:pow(n%p,-1,p)
    def missing(x):
        num,rem=divmod(Dy,V-x);assert rem.is_zero()
        num*=V*(V-1)
        s=sum(int(num[j])*inv(j+1) for j in range(num.degree()+1))%p
        assert s!=0
        return x*(x-1)*inv(s)%p
    c={a:missing(a) for a in grid}

    @lru_cache(None)
    def field(d):
        W=fq_default_poly_ctx(p,d)
        model=MF(list(map(int,W.base_field().modulus().coeffs())))
        assert model.degree()==d and model.is_monic() and model.is_irreducible()
        return W

    @lru_cache(None)
    def profiles(d, homes, factor):
        K=field(d);X,O,Z=K([0,1]),K([1]),K([])
        one,zero=O[0],Z[0]
        def J(h):return K([0]+[a*inv(j+1) for j,a in enumerate(h)])
        fixed=list(data[homes][0])
        w=K(fixed)
        f=K(list(factor))
        ans=f.roots()
        assert sum(m for _,m in ans)==f.degree()
        assemble=O
        for s,m in ans:
            assert f(s)==zero
            assemble*= (X-s)**m
        assert f==assemble
        output=[]
        for s,m in ans:
            H=1+s*s-4*s
            g=-s*(1+s)
            assert H!=zero and g!=zero and (2*s-1)!=zero and (2-s)!=zero
            Lam=3*g**4-4*(1+s)*g**3*H+6*s*g*g*H*H
            A=K([v*((2*s-1)*s**j-s**3*(2-s)) for j,v in enumerate(fixed)])
            B=K([v*((2*s-1)*g**j*H**(4-j)-Lam) for j,v in enumerate(fixed)])
            assert A.degree()==3
            z0=A.gcd(B)
            assert z0.degree()==1 and z0[1]!=zero
            a=-z0[0]/z0[1]
            b=s*a
            z=g*a/H
            assert A(a)==zero and B(a)==zero
            assert a!=zero and b!=zero and z!=zero and a!=b and a!=z and b!=z
            assert w(a)!=zero and w(b)!=zero and w(z)!=zero
            p3=X*(X-a)*(X-b)
            p4=p3*(X-z)
            ph=J(p3);U=J(X*p3);P=J(ph)
            assert ph(a)!=zero and ph(b)!=zero
            e1=(U(b)/ph(b)-U(a)/ph(a))/(b-a)
            e0=U(a)/ph(a)-a*e1
            assert e0!=z
            e=K([e0,e1])
            T=w*(ph(a)/w(a))
            E=p4*(P-T*(X-e))+(T-ph)*(J(p4)-T*(e-z))
            h3=(X-a)*(X-b)*(X-z)
            assert E.degree()==8
            base,rem=divmod(E,h3*h3)
            assert rem.is_zero() and base.degree()==2
            base*=one/base[2]
            assert base[2]==one
            output.append((h3,base,m,(a,b,z,ph,T,e,p4)))
        return output


    same=different=branches=0
    maxdeg=0
    def I(K,f):
        return K([0]+[v*inv(i+1) for i,v in enumerate(f)])
    def norm(A,B,q):
        return A*A-q[1]*A*B+q[0]*B*B
    for homes,(wc,fs) in data.items():
        rev=tuple(sorted((1-x)%p for x in homes))
        _,gs=data[rev]
        marks=tuple(x for x in grid if x not in homes)
        for f,mf in fs:
            for g,mg in gs:
                # Contains every root of both ratio factors and of the left
                # fourth quadratic over their generated compositum.
                deg=2*lcm(len(f)-1,len(g)-1)
                maxdeg=max(maxdeg,deg)
                L=field(deg)
                X,O,Z=L([0,1]),L([1]),L([])
                one,zero=O[0],Z[0]
                W=L(list(wc))
                moment={x:(one/c[x])*W(x)**2 for x in marks}
                assert all(a!=zero for a in moment.values())

                @lru_cache(None)
                def marked_fourth(info,a0):
                    a,b,z,ph,T,e,p4=info
                    assert T(a0)!=zero
                    m0=X*T(a0)
                    out=p4(a0)*(I(L,ph)(a0)-m0*(a0-e(a0)))+(m0-ph(a0))*(I(L,p4)(a0)-m0*(e(a0)-z))
                    assert out.degree()==2
                    return out/out[2]
                @lru_cache(None)
                def marked_fifth(info,m,mark):
                    a,b,z,ph,T,e,p4=info
                    rows=(a,b,z,m)
                    assert m!=zero and all(x!=y for x,y in combinations(rows,2))
                    assert all(T(x)!=zero for x in rows) and T(mark)!=zero
                    h4=O
                    for y in rows:h4*=X-y
                    p5=X*h4
                    W4=T-h4*(T(0)/h4(0))
                    assert W4(0)==zero and all(W4(x)==T(x) for x in rows)
                    JW4=I(L,W4); JP5=I(L,p5)
                    v0=v1=zero
                    for i,x in enumerate(rows):
                        card=one
                        for j,y in enumerate(rows):
                            if i!=j:card*=(mark-y)/(x-y)
                        v0+=card*JW4(x)/T(x)
                        v1+=card*JP5(x)/T(x)
                    A=X*T(mark)
                    ans=p5(mark)*(JW4(mark)-A*v0)+(A-W4(mark))*(JP5(mark)-A*v1)
                    assert ans.degree()==2
                    return ans/ans[2]

                for hleft,qleft,ms,left in profiles(deg,homes,f):
                    roots=qleft.roots()
                    assert sum(j for _,j in roots)==2
                    back=O
                    for m,j in roots:
                        assert qleft(m)==zero
                        back*= (X-m)**j
                    assert back==qleft
                    for m,mt in roots:
                        h4=hleft*(X-m)
                        lquad={a:marked_fifth(left,m,a) for a in marks}
                        for hright,qright,mr,right in profiles(deg,rev,g):
                            count=mf*mg*ms*mr*mt
                            B={x:-h4(x)*hright(1-x) for x in grid}
                            assert all(B[x]!=zero for x in homes)
                            Qint=Z
                            for i,x in enumerate(homes):
                                num=O;den=1
                                for j,y in enumerate(homes):
                                    if i!=j:num*=X-y;den=den*(x-y)%p
                                Qint+=num*(c[x]*inv(den)/B[x])
                            assert all(Qint(x)*B[x]==one*c[x] for x in homes)
                            Tau={a:B[a]*Qint(a)/c[a] for a in marks}
                            rquad={b:marked_fourth(right,1-b) for b in marks}
                            branches+=count
                            for a in marks:
                                qa=lquad[a];al,be=qa[1],qa[0]
                                for b in marks:
                                    qb=rquad[b]
                                    if a==b:
                                        A=1-X; Bp=(1-Tau[a])*X-1
                                        same+=count
                                    else:
                                        P1=(1-Tau[b])*X-1
                                        P2=X*X-X
                                        A=(-moment[a]*be)*P1+moment[b]*P2
                                        Bp=(-moment[a]*(al+1))*P1-moment[b]*(1-Tau[a])*P2
                                        different+=count
                                    R=norm(A,Bp,qa)
                                    assert R.gcd(qb).degree()==0
                                    if direct:
                                        # Independent four-dimensional
                                        # multiplication norm after both reductions.
                                        aa0=A%qb;bb0=Bp%qb
                                        ell,eta=qb[1],qb[0]
                                        cur=[aa0[0],bb0[0],aa0[1],bb0[1]]
                                        def mul_l(t):
                                            a,b,c,d=t
                                            return [-be*b,a-al*b,-be*d,c-al*d]
                                        def mul_r(t):
                                            a,b,c,d=t
                                            return [-eta*c,-eta*d,a-ell*c,b-ell*d]
                                        cols=[cur,mul_l(cur),mul_r(cur),mul_l(mul_r(cur))]
                                        dt=zero
                                        for perm in permutations(range(4)):
                                            q=one
                                            for i,j in enumerate(perm):q*=cols[j][i]
                                            bit=sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4))%2
                                            dt+=q if bit==0 else -q
                                        rr=R%qb
                                        assert dt==rr[0]**2-ell*rr[0]*rr[1]+eta*rr[1]**2 and dt!=zero
    assert (branches,same,different,maxdeg)==(4000,12000,24000,80)
    print(p,"4000 paired fourth-root branches; 12000 same and 24000 different anomaly exclusions; max extension 80")
