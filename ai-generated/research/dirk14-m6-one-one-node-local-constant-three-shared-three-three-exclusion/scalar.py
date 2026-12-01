#!/usr/bin/env python3
"""Complete 3+3 fourth-amplitude and genuine fifth-contact atlas."""
from itertools import combinations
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
            ph=J(p3);U=J(X*p3)
            assert ph(a)!=zero and ph(b)!=zero
            e1=(U(b)/ph(b)-U(a)/ph(a))/(b-a)
            e0=U(a)/ph(a)-a*e1
            assert e0!=z
            e=K([e0,e1])
            T=w*(ph(a)/w(a))
            assert T(a)==ph(a) and T(b)==ph(b) and T(z)==ph(z)
            assert all(U(t)==T(t)*e(t) for t in (a,b,z))
            h3=(X-a)*(X-b)*(X-z)
            output.append((h3,m,(a,b,z,ph,T,e,p4)))
        return output


    def I(K,f):
        return K([0]+[v*inv(i+1) for i,v in enumerate(f)])

    def exact_roots(f,X,O,z):
        roots=f.roots()
        assert sum(j for _,j in roots)==f.degree()
        back=O
        for u,j in roots:
            assert f(u)==z
            back*=(X-u)**j
        assert back==f
        return roots

    def checked_coprime(f,g):
        # Independent determinant of multiplication by f on the algebra
        # K[x]/g in bases (1,x) or (1,x,x²).  Direct uses no polynomial
        # remainders to produce the columns: Horner uses only the companion.
        d=g.degree()
        assert d in (2,3)
        coprime=f.gcd(g).degree()==0
        if direct:
            q=[g[i]/g[d] for i in range(d)]
            def mulx(vec):
                return [-(vec[-1]*q[0])]+[vec[i-1]-vec[-1]*q[i] for i in range(1,d)]
            v=[g[0]-g[0]]*d
            for a in reversed(f.coeffs()):
                v=mulx(v)
                v[0]+=a
            cols=[v]
            for _ in range(d-1):cols.append(mulx(cols[-1]))
            if d==2:
                a,b=cols[0]
                c,e=cols[1]
                dt=a*e-b*c
            else:
                a,b,c=cols[0]
                r,s,t=cols[1]
                x,y,z=cols[2]
                dt=a*(s*z-t*y)-r*(b*z-c*y)+x*(b*t-c*s)
            assert coprime==(dt!=g[0]-g[0])
        return coprime

    from collections import Counter
    cnt=Counter()
    for homes,(wc,fs) in data.items():
        rev=tuple(sorted((1-x)%p for x in homes))
        _,gs=data[rev]
        marks=tuple(x for x in grid if x not in homes)
        for f,mf in fs:
            for g,mg in gs:
                deg=2*lcm(len(f)-1,len(g)-1)
                cnt["maxdeg"]=max(cnt["maxdeg"],deg)
                L=field(deg)
                X,O,Z=L([0,1]),L([1]),L([])
                one,zero=O[0],Z[0]
                W=L(list(wc))
                moment={x:(one/c[x])*W(x)**2 for x in marks}
                assert all(a!=zero for a in moment.values())
                @lru_cache(None)
                def marked_fourth(info,a0):
                    a,b,z,ph,T,e,p4=info
                    assert T(a0)!=zero and p4(a0)!=zero
                    t=X*T(a0)
                    out=p4(a0)*(I(L,ph)(a0)-t*(a0-e(a0)))+(t-ph(a0))*(I(L,p4)(a0)-t*(e(a0)-z))
                    assert out.degree()==2
                    return out/out[2]

                @lru_cache(None)
                def fifth_data(h3,info,m,U):
                    a,b,z,ph,T,e,p4=info
                    roots=(a,b,z,m)
                    ts=tuple(T(x) for x in roots[:3])+(T(m)*U,)
                    assert zero not in ts and p4(m)!=zero
                    W4=ph+p4*((ts[3]-ph(m))/p4(m))
                    assert W4(0)==zero and all(W4(x)==v for x,v in zip(roots,ts))
                    p5=p4*(X-m)
                    Jw,Jp=I(L,W4),I(L,p5)
                    k=(ts[3]-ph(m))/p4(m)
                    v0=X-e+k*(e-z)
                    v1=Z
                    for i,x in enumerate(roots):
                        num=O;den=one
                        for j,y in enumerate(roots):
                            if i!=j:num*=X-y;den*=x-y
                        assert den!=zero
                        v1+=num*(Jp(x)/(ts[i]*den))
                    assert all(v0(x)*t==Jw(x) and v1(x)*t==Jp(x) for x,t in zip(roots,ts))
                    if direct:
                        # A second interpolator: Newton divided differences.
                        dd=[Jp(x)/t for x,t in zip(roots,ts)]
                        for k in range(1,4):
                            for j in reversed(range(k,4)):
                                dd[j]=(dd[j]-dd[j-1])/(roots[j]-roots[j-k])
                        P=Z
                        for j in reversed(range(4)):P=P*(X-roots[j])+dd[j]
                        assert P==v1
                    R=p5*(Jw-T*v0)+(T-W4)*(Jp-T*v1)
                    E,rem=divmod(R,h3*h3)
                    assert rem.is_zero() and E.degree()<=4
                    pure=v1(0)==zero
                    options={}
                    for r0 in marks:
                        if r0==m:
                            continue
                        assert r0 not in roots and p5(r0)!=zero
                        t=T(r0)*X
                        options[r0]=p5(r0)*(Jw(r0)-t*v0(r0))+(t-W4(r0))*(Jp(r0)-t*v1(r0))
                    return pure,E,options

                for hleft,ml,left in profiles(deg,homes,f):
                    Lqs={a:marked_fourth(left,a) for a in marks}
                    Lrs={a:exact_roots(Lqs[a],X,O,zero) for a in marks}
                    for hright,mr,right in profiles(deg,rev,g):
                        hc=hright.compose(1-X)
                        B=-hleft*hc
                        assert B.degree()==6 and B[6]==one
                        assert all(B(x)!=zero for x in homes+marks)
                        Qint=Z
                        for i,x in enumerate(homes):
                            num=O;den=1
                            for j,y in enumerate(homes):
                                if i!=j:num*=X-y;den=den*(x-y)%p
                            Qint+=num*(c[x]*inv(den)/B(x))
                        assert Qint.degree()<=2 and all(Qint(x)*B(x)==one*c[x] for x in homes)
                        A={a:B(a)*Qint(a)/c[a] for a in marks}
                        Fs={a:B(a)*W(a)/c[a] for a in marks}
                        assert all(Fs[a]!=zero for a in marks)
                        Rqs={a:marked_fourth(right,1-a) for a in marks}
                        Rrs={a:exact_roots(Rqs[a],X,O,zero) for a in marks}
                        mul=mf*mg*ml*mr
                        cnt["rbr"]+=mul
                        for a in marks:
                            for b in marks:
                                same=a==b
                                for U,ma in Lrs[a]:
                                    for V,mb in Rrs[b]:
                                        count=mul*ma*mb
                                        cnt["same" if same else "diff"]+=count
                                        assert U!=zero and V!=zero
                                        ua=(1-A[a])*U-1
                                        if same:
                                            H=moment[a]*U*V
                                            S=((1-A[a])*H-moment[a]*(U+V-1))/Fs[a]
                                        else:
                                            ub=(1-A[b])*V-1
                                            ra=moment[a]*U*(U-1)
                                            rb=moment[b]*V*(V-1)
                                            delta=-ua*Fs[b]*V+ub*Fs[a]*U
                                            assert delta!=zero
                                            H=(-ra*Fs[b]*V+rb*Fs[a]*U)/delta
                                            S=(ua*rb-ub*ra)/delta
                                        assert H!=zero and S!=zero
                                        eq=lambda rho,u: ((1-A[rho])*u-1)*H-Fs[rho]*u*S==moment[rho]*u*(u-1)
                                        assert eq(a,U) and eq(b,V)
                                        hull=H*Qint+S*W
                                        assert all(hull(x)*B(x)==H*c[x] for x in homes)

                                        # One true fifth in the original
                                        # forward orientation suffices.
                                        pure,E,options=fifth_data(hleft,left,a,U)
                                        cnt["pure"]+=count
                                        assert not pure
                                        assert hull.degree()==3 and hull[3]==S
                                        assert checked_coprime(E,hull)
                                        cnt["regular"]+=count
                                        for j in marks:
                                            if j==a:continue
                                            F=options[j]
                                            if j==b:
                                                # The known reverse fourth is
                                                # the other actual amplitude.
                                                u=H/(moment[j]*V)
                                                assert eq(j,u)
                                                if direct:
                                                    tau=A[j]+Fs[j]*S/H
                                                    assert (u-1)*(V-1)==tau*u*V
                                                assert F(u)!=zero
                                                cnt["mate"]+=count
                                            else:
                                                sm=1+((1-A[j])*H-Fs[j]*S)/moment[j]
                                                qp=X*X-sm*X+H/moment[j]
                                                assert checked_coprime(F,qp)
                                                cnt["new"]+=count
    assert len(data)==20
    assert tuple(cnt[k] for k in ("rbr","same","diff","pure","regular","mate","new","maxdeg"))==(
        2000,24000,48000,72000,72000,48000,96000,80)
    print(p,"2000 paired early profiles; 24000 same / 48000 different marked amplitudes; "
          "72000 pure and 72000 regular, 48000 opposite mate and 96000 other-mark rejections; max extension 80")
