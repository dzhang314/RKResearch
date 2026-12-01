#!/usr/bin/env python3
"""The genuinely new AAR case of actual 4+0."""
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
        assert d in (2,3,4)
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
                def det3(q):
                    a,b,c=q[0]
                    r,s,t=q[1]
                    x,y,z=q[2]
                    return a*(s*z-t*y)-r*(b*z-c*y)+x*(b*t-c*s)
                if d==3:
                    dt=det3(cols)
                else:
                    dt=sum((-1)**j*cols[j][0]*det3([v[1:] for i,v in enumerate(cols) if i!=j])
                           for j in range(4))
            assert coprime==(dt!=g[0]-g[0])
        return coprime

    @lru_cache(None)
    def aar(d,homes,first,second):
        K=field(d);X,O,Z=K([0,1]),K([1]),K([])
        one,zero=O[0],Z[0]
        w=K(list(data[homes][0]))
        a,b=one*first,one*second
        ar=a*a+b*b-4*a*b
        assert ar!=zero and a!=zero and b!=zero and a!=b
        z=-a*b*(a+b)/ar
        assert z!=zero and all(z!=g for g in grid)
        assert w(a)!=zero and w(b)!=zero and w(z)!=zero
        p3=X*(X-a)*(X-b)
        p4=p3*(X-z)
        ph=I(K,p3);U=I(K,X*p3)
        assert ph(a)!=zero and ph(b)!=zero and ph(z)!=zero
        e1=(U(b)/ph(b)-U(a)/ph(a))/(b-a)
        e0=U(a)/ph(a)-a*e1
        e=K([e0,e1])
        assert e0!=z
        T=w*(ph(z)/w(z))
        assert T(z)==ph(z)
        assert all(U(t)==ph(t)*e(t) for t in (a,b,z))
        am1=ph(a)/T(a)
        am2=ph(b)/T(b)
        assert am1!=zero and am2!=zero
        hreg=X-z
        E=p4*(I(K,ph)-T*(X-e))+(T-ph)*(I(K,p4)-T*(e-z))
        q,rem=divmod(E,hreg*hreg)
        assert rem.is_zero() and q.degree()<=6
        return hreg,(a,b,z,ph,T,e,p4),am1,am2,q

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
            yb=(1-b)%p
            for j2 in marks:
                if j2==b:continue
                y2=(1-j2)%p
                for f,mf in fs:
                    deg=4*(len(f)-1)
                    cnt["maxdeg"]=max(cnt["maxdeg"],deg)
                    L=field(deg)
                    X,O,Z=L([0,1]),L([1]),L([])
                    one,zero=O[0],Z[0]
                    W=L(list(wc))
                    M={x:(one/c[x])*W(x)**2 for x in marks}
                    assert all(a!=zero for a in M.values())
                    hright,right,Vb,V2,ereg=aar(deg,rev,yb,y2)
                    nextlabel=next(x for x in marks if x not in (b,j2))
                    C4=next_mark(deg,right,one*(1-nextlabel))
                    for hleft,qleft,ml,left in profiles(deg,homes,f):
                        for m,mm in exact_roots(qleft,X,O,zero):
                            B=-hleft*(X-m)*hright.compose(1-X)
                            assert B.degree()==5 and B[5]==one
                            assert all(B(x)!=zero for x in homes+marks)
                            Qint=Z
                            for i,x in enumerate(homes):
                                num=O;den=1
                                for j,y in enumerate(homes):
                                    if i!=j:num*=X-y;den=den*(x-y)%p
                                Qint+=num*(c[x]*inv(den)/B(x))
                            assert Qint.degree()<=2 and all(Qint(x)*B(x)==one*c[x] for x in homes)
                            A={a:B(a)*Qint(a)/c[a] for a in marks}
                            F={a:B(a)*W(a)/c[a] for a in marks}
                            assert all(F[a]!=zero for a in marks)
                            mul=mf*ml*mm
                            cnt["rbr"]+=mul
                            marked={b:Vb,j2:V2}
                            def line(j,u):
                                assert u!=zero
                                return (((1-A[j])*u-1)/(F[j]*u),-M[j]*(u-1)/F[j])
                            db,eb=line(b,Vb)
                            dz,ez=line(j2,V2)
                            sep=one*(j2-b)
                            assert sep!=zero
                            d1=(dz-db)/sep
                            e1=(ez-eb)/sep
                            d0=db-b*d1
                            e0=eb-b*e1
                            for a in marks:
                                q=marked_fifth(deg,left,m,one*a)
                                for U,mu in exact_roots(q,X,O,zero):
                                    count=mul*mu
                                    assert U!=zero
                                    same=a in marked
                                    cnt["same" if same else "diff"]+=count
                                    if same:
                                        H=M[a]*U*marked[a]
                                        hold=((1-A[a])*H-M[a]*(U+marked[a]-1))/F[a]
                                        assert hold==(d0+a*d1)*H+e0+a*e1
                                    else:
                                        da,ea=line(a,U)
                                        den=da-(d0+a*d1)
                                        assert den!=zero
                                        H=(e0+a*e1-ea)/den
                                        if direct:
                                            # Independent determinant of the
                                            # original unscaled signed rows.
                                            mat=[((1-A[j])*u-1,-F[j]*u,-F[j]*u*j)
                                                 for j,u in ((a,U),(b,Vb),(j2,V2))]
                                            (i,j,k),(l,m0,n),(o,r,s)=mat
                                            dt=i*(m0*s-n*r)-j*(l*s-n*o)+k*(l*r-m0*o)
                                            assert dt==(F[a]*U)*(F[b]*Vb)*(F[j2]*V2)*sep*den
                                    S0,S1=d0*H+e0,d1*H+e1
                                    assert H!=zero and S1!=zero
                                    eq=lambda rho,u: ((1-A[rho])*u-1)*H-F[rho]*u*(S0+rho*S1)==M[rho]*u*(u-1)
                                    assert eq(a,U) and all(eq(j,u) for j,u in marked.items())
                                    hull=H*Qint+(S0+S1*X)*W
                                    assert hull.degree()==4 and hull[4]==S1
                                    assert all(hull(x)*B(x)==H*c[x] for x in homes)
                                    # The zero-side fourth alone now suffices.
                                    cnt["pure"]+=count
                                    r_hull=hull.compose(1-X)
                                    assert r_hull.degree()==4 and r_hull[4]==S1
                                    assert checked_coprime(ereg,r_hull)
                                    cnt["regular"]+=count
                                    j=nextlabel
                                    if j==a:
                                        mate=H/(M[j]*U)
                                        assert eq(j,mate)
                                        if direct:
                                            tau=A[j]+F[j]*(S0+j*S1)/H
                                            assert (mate-1)*(U-1)==tau*mate*U
                                        assert C4(mate)!=zero
                                        cnt["mate"]+=count
                                    else:
                                        sm=1+((1-A[j])*H-F[j]*(S0+j*S1))/M[j]
                                        qp=X*X-sm*X+H/M[j]
                                        assert checked_coprime(C4,qp)
                                        cnt["other"]+=count
    keys=("rbr","same","diff","pure","regular","mate","other")
    assert tuple(cnt[k] for k in keys)==(2400,9600,4800,14400,14400,4800,9600)
    print(p,"AAR: 2400 paired; 9600 shared / 4800 distinct; 14400 pure and regular,"
          " 4800 mate and 9600 other-mark rejections; max extension",cnt["maxdeg"])
