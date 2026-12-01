#!/usr/bin/env python3
"""Complete 4+2 marked-third and genuine adjacent-contact atlas."""
from itertools import combinations
from functools import lru_cache
from math import isqrt, lcm
from sys import argv
from flint import nmod_poly,nmod_mpoly_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx,fmpz_poly

assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
D=[1,-27,225,-825,1485,-1287,429]
# Integer identity for each coefficient of the marked-third sextic,
# independent of the fixed cubic or the numerical value of the mark.
t=fmpz_poly([0,1]); h=t*t-4*t+1; g=-t*(t+1)
terms=(-(t-1)**2*(t+1)**4, h*(t+1)**2*(t*t-t+1), -h*h*(t+1)**2, 3*h**3)
for j,f in enumerate(terms):
    assert t**3*(t-1)*f==h**j*g**(3-j)*((2*t-1)*t**j-t**3*(2-t))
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
            E=p4*(J(ph)-T*(X-e))+(T-ph)*(J(p4)-T*(e-z))
            q,rem=divmod(E,h3*h3)
            assert rem.is_zero() and q.degree()==2
            output.append((h3,q/q[2],m,(a,b,z,ph,T,e,p4)))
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

    two_data={}
    HR=1+V*V-4*V
    GR=-V*(V+1)
    for homes,(wc,fs) in data.items():
        for mark in grid:
            if mark in homes:
                continue
            sd=(-wc[0]*(V-1)**2*(V+1)**4
                +wc[1]*mark*HR*(V+1)**2*(V*V-V+1)
                -wc[2]*mark**2*HR**2*(V+1)**2
                +3*mark**3*HR**3)
            check=sum(wc[j]*mark**j*HR**j*GR**(3-j)*((2*V-1)*V**j-V**3*(2-V))
                      for j in range(4))
            assert sd*V**3*(V-1)==check
            assert sd.degree()==6 and sd.gcd(forbidden).degree()==0
            lc,fs2=sd.factor()
            assemble=nmod_poly([int(lc)],p)
            for f,m in fs2:
                q=MF(list(map(int,f.coeffs())))
                assert q.is_monic() and q.is_irreducible()
                assemble*=f**m
            assert assemble==sd and sum(f.degree()*m for f,m in fs2)==6
            two_data[homes,mark]=[(tuple(map(int,f.coeffs())),m) for f,m in fs2]
    assert len(two_data)==60

    @lru_cache(None)
    def two_profiles(d,homes,mark,factor):
        K=field(d);X,O,Z=K([0,1]),K([1]),K([])
        one,zero=O[0],Z[0]
        w=K(list(data[homes][0]))
        out=[]
        for s,m in exact_roots(K(list(factor)),X,O,zero):
            hh=1+s*s-4*s; gg=-s*(1+s)
            assert hh!=zero and gg!=zero and (2*s-1)!=zero and (2-s)!=zero
            z=one*mark; a=z*hh/gg; b=s*a
            assert a!=zero and b!=zero and z!=zero and a!=b and a!=z and b!=z
            assert w(a)!=zero and w(b)!=zero and w(z)!=zero
            p3=X*(X-a)*(X-b)
            p4=p3*(X-z)
            ph=I(K,p3);U=I(K,X*p3)
            assert ph(a)!=zero and ph(b)!=zero and ph(z)!=zero
            e1=(U(b)/ph(b)-U(a)/ph(a))/(b-a)
            e0=U(a)/ph(a)-a*e1
            e=K([e0,e1])
            assert e0!=z
            T=w*(ph(a)/w(a))
            assert T(a)==ph(a) and T(b)==ph(b)
            assert all(U(t)==ph(t)*e(t) for t in (a,b,z))
            amp=ph(z)/T(z)
            assert amp!=zero
            h2=(X-a)*(X-b)
            E=p4*(I(K,ph)-T*(X-e))+(T-ph)*(I(K,p4)-T*(e-z))
            q,rem=divmod(E,h2*h2)
            assert rem.is_zero() and q.degree()<=4
            out.append((h2,m,(a,b,z,ph,T,e,p4),amp,q))
        return out

    @lru_cache(None)
    def marked_fifth(d,info,m,mark):
        L=field(d); X,O,Z=L([0,1]),L([1]),L([])
        one,zero=O[0],Z[0]
        a,b,z,ph,T,e,p4=info
        roots=(a,b,z,m)
        assert all(x!=y for x,y in combinations(roots,2))
        assert m!=zero and mark!=zero and p4(m)!=zero
        ts=tuple(T(x) for x in roots)
        assert zero not in ts and T(mark)!=zero
        k=(T(m)-ph(m))/p4(m)
        W4=ph+k*p4
        p5=(X-m)*p4
        assert p5(mark)!=zero
        assert W4(0)==zero and all(W4(x)==v for x,v in zip(roots,ts))
        Jw,Jp=I(L,W4),I(L,p5)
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
            dd=[Jp(x)/t for x,t in zip(roots,ts)]
            for k in range(1,4):
                for j in reversed(range(k,4)):
                    dd[j]=(dd[j]-dd[j-1])/(roots[j]-roots[j-k])
            P=Z
            for j in reversed(range(4)):P=P*(X-roots[j])+dd[j]
            assert P==v1
        t=X*T(mark)
        F=p5(mark)*(Jw(mark)-t*v0(mark))+(t-W4(mark))*(Jp(mark)-t*v1(mark))
        assert F.degree()==2
        return F/F[2]

    @lru_cache(None)
    def next_mark(d,info,mark):
        L=field(d); X,O,Z=L([0,1]),L([1]),L([])
        a,b,z,ph,T,e,p4=info
        assert T(mark)!=Z[0] and p4(mark)!=Z[0]
        t=X*T(mark)
        F=p4(mark)*(I(L,ph)(mark)-t*(mark-e(mark)))+(t-ph(mark))*(I(L,p4)(mark)-t*(e(mark)-z))
        assert F.degree()<=2
        return F

    from collections import Counter
    cnt=Counter()
    for homes,(wc,fs) in data.items():
        rev=tuple(sorted((1-x)%p for x in homes))
        marks=tuple(x for x in grid if x not in homes)
        for b in marks:
            zb=(1-b)%p
            gs=two_data[rev,zb]
            for f,mf in fs:
                for g,mg in gs:
                    deg=4*lcm(len(f)-1,len(g)-1)
                    cnt["maxdeg"]=max(cnt["maxdeg"],deg)
                    L=field(deg)
                    X,O,Z=L([0,1]),L([1]),L([])
                    one,zero=O[0],Z[0]
                    W=L(list(wc))
                    moment={x:(one/c[x])*W(x)**2 for x in marks}
                    assert all(a!=zero for a in moment.values())
                    for hleft,qleft,ml,left in profiles(deg,homes,f):
                        for m,mm in exact_roots(qleft,X,O,zero):
                            h4=hleft*(X-m)
                            lquad={a:marked_fifth(deg,left,m,one*a) for a in marks}
                            lr={a:exact_roots(lquad[a],X,O,zero) for a in marks}
                            for hright,mr,right,Vamp,ereg in two_profiles(deg,rev,zb,g):
                                B=h4*hright.compose(1-X)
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
                                mul=mf*mg*ml*mr*mm
                                cnt["rbr"]+=mul
                                for a in marks:
                                    same=a==b
                                    for U,mu in lr[a]:
                                        v=Vamp
                                        count=mul*mu
                                        cnt["same" if same else "diff"]+=count
                                        assert U!=zero and v!=zero
                                        ua=(1-A[a])*U-1
                                        if same:
                                            H=moment[a]*U*v
                                            S=((1-A[a])*H-moment[a]*(U+v-1))/Fs[a]
                                        else:
                                            ub=(1-A[b])*v-1
                                            ra=moment[a]*U*(U-1)
                                            rb=moment[b]*v*(v-1)
                                            delta=-ua*Fs[b]*v+ub*Fs[a]*U
                                            assert delta!=zero
                                            H=(-ra*Fs[b]*v+rb*Fs[a]*U)/delta
                                            S=(ua*rb-ub*ra)/delta
                                        assert H!=zero and S!=zero
                                        eq=lambda rho,u: ((1-A[rho])*u-1)*H-Fs[rho]*u*S==moment[rho]*u*(u-1)
                                        assert eq(a,U) and eq(b,v)
                                        hull=H*Qint+S*W
                                        assert hull.degree()==3 and hull[3]==S
                                        assert all(hull(x)*B(x)==H*c[x] for x in homes)
                                        # Test the fourth, in the bank with
                                        # exactly two regulars ahead of its mark.
                                        cnt["pure"]+=count
                                        r_hull=hull.compose(1-X)
                                        assert r_hull.degree()==3 and r_hull[3]==-S
                                        assert checked_coprime(ereg,r_hull)
                                        cnt["regular"]+=count
                                        for j in marks:
                                            if j==b:continue
                                            F=next_mark(deg,right,one*(1-j))
                                            if j==a:
                                                u=H/(moment[j]*U)
                                                assert eq(j,u)
                                                if direct:
                                                    tau=A[j]+Fs[j]*S/H
                                                    assert (u-1)*(U-1)==tau*u*U
                                                assert F(u)!=zero
                                                cnt["mate"]+=count
                                            else:
                                                sm=1+((1-A[j])*H-Fs[j]*S)/moment[j]
                                                qp=X*X-sm*X+H/moment[j]
                                                assert checked_coprime(F,qp)
                                                cnt["other"]+=count
    assert tuple(cnt[k] for k in ("rbr","same","diff","pure","regular","mate","other","maxdeg"))==(
        7200,14400,28800,43200,43200,28800,57600,120)
    print(p,"7200 paired marked-third and regular-fourth profiles; 14400 same / 28800 different "
          "observed amplitudes; 43200 pure and 43200 regular, 28800 opposite mate and 57600 "
          "other-mark rejections; max extension 120")
