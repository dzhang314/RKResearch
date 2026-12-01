#!/usr/bin/env python3
"""Independent actual 4+1 atlas, third regular and third distinct mark."""
from itertools import combinations
from functools import lru_cache
from math import isqrt, lcm
from sys import argv
from flint import nmod_poly,nmod_mpoly_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx,fmpz_poly

assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
D=[1,-27,225,-825,1485,-1287,429]
# Integer coefficient identities for the suffix-regular sextic.
t=fmpz_poly([0,1]); h=t*t-4*t+1; g=-t*(t+1)
lam=3*g**4-4*(1+t)*g**3*h+6*t*g*g*h*h
def q_terms(t):
    return (-(t**4-11*t**3+36*t*t-8*t-2)*(t-1)**2,
            t*(t+1)*(t*t-t+1)*(t*t-8*t+3),
            -t*t*(t*t+5*t-2)*(t+1)**2,
            -3*t**3*(3*t-1)*(t+1)**2)
for j,f in enumerate(q_terms(t)):
    assert t**3*(t-1)*(t-2)**2*f==t**3*(2-t)*g**j*h**(4-j)-lam*t**j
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

    one_data={}
    qtc=q_terms(V)
    for homes,(wc,fs) in data.items():
        for mark in grid:
            if mark in homes:
                continue
            sd=sum(wc[j]*mark**j*qtc[j] for j in range(4))
            assert sd.degree()==6 and sd.gcd(forbidden).degree()==0
            lc,fs2=sd.factor()
            assemble=nmod_poly([int(lc)],p)
            for f,m in fs2:
                q=MF(list(map(int,f.coeffs())))
                assert q.is_monic() and q.is_irreducible()
                assemble*=f**m
            assert assemble==sd and sum(f.degree()*m for f,m in fs2)==6
            one_data[homes,mark]=[(tuple(map(int,f.coeffs())),m) for f,m in fs2]
    assert len(one_data)==60
    mark_pair_data={}
    for b in grid:
        for z in grid:
            if b==z:continue
            qa=(b+z)*V*V+(b*b-4*b*z)*V+z*b*b
            test=V*(V-b)*(V-z)*(V-2*b)*(2*V-b)*(V+b)*(3*V*V-7*b*V+3*b*b)
            for f0 in grid:test*=V-f0
            assert qa.degree()==2 and qa.gcd(test).degree()==0
            qa*=inv(int(qa[2]))
            mark_pair_data[b,z]=tuple(map(int,qa.coeffs()))
    assert len(mark_pair_data)==30

    @lru_cache(None)
    def right_profiles(d,homes,b_label,z_label,factor):
        K=field(d);X,O,Z=K([0,1]),K([1]),K([])
        one,zero=O[0],Z[0]
        w=K(list(data[homes][0]))
        out=[]
        b=one*b_label
        for s,m in exact_roots(K(list(factor)),X,O,zero):
            if z_label is None:
                hh=1+s*s-4*s; gg=-s*(1+s)
                assert hh!=zero and gg!=zero and (2*s-1)!=zero and (2-s)!=zero
                a=s*b; z=b*gg/hh
            else:
                a=s; z=one*z_label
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
            assert T(a)==ph(a)
            assert all(U(t)==ph(t)*e(t) for t in (a,b,z))
            amb=ph(b)/T(b)
            assert amb!=zero
            if z_label is None:
                assert T(z)==ph(z)
                hreg=(X-a)*(X-z)
                amz=None
            else:
                hreg=X-a
                amz=ph(z)/T(z)
                assert amz!=zero
            E=p4*(I(K,ph)-T*(X-e))+(T-ph)*(I(K,p4)-T*(e-z))
            q,rem=divmod(E,hreg*hreg)
            assert rem.is_zero() and q.degree()<=8-2*hreg.degree()
            out.append((hreg,m,(a,b,z,ph,T,e,p4),amb,amz,q))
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
    census={False:Counter(), True:Counter()}
    for homes,(wc,fs) in data.items():
        rev=tuple(sorted((1-x)%p for x in homes))
        marks=tuple(x for x in grid if x not in homes)
        for b in marks:
            yb=(1-b)%p
            for zmark in (None,)+tuple(a for a in marks if a!=b):
                double=zmark is not None
                cnt=census[double]
                yz=None if zmark is None else (1-zmark)%p
                gs=one_data[rev,yb] if not double else [(mark_pair_data[yb,yz],1)]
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
                                for hright,mr,right,Vb,Vz,ereg in right_profiles(deg,rev,yb,yz,g):
                                    B=(-1 if double else 1)*h4*hright.compose(1-X)
                                    assert B.degree()==(5 if double else 6) and B[B.degree()]==one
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
                                    mul=mf*mg*ml*mr*mm
                                    cnt["rbr"]+=mul
                                    marked={b:Vb}
                                    if double:marked[zmark]=Vz
                                    for a in marks:
                                        same=a in marked
                                        for U,mu in lr[a]:
                                            count=mul*mu
                                            cnt["same" if same else "diff"]+=count
                                            assert U!=zero

                                            def line(j,u):
                                                assert u!=zero
                                                return (((1-A[j])*u-1)/(F[j]*u),-moment[j]*(u-1)/F[j])

                                            if not double:
                                                if same:
                                                    H=moment[a]*U*Vb
                                                    S0=((1-A[a])*H-moment[a]*(U+Vb-1))/F[a]
                                                else:
                                                    d0,e0=line(a,U)
                                                    d1,e1=line(b,Vb)
                                                    assert d0!=d1
                                                    if direct:
                                                        ma=(1-A[a])*U-1
                                                        mb=(1-A[b])*Vb-1
                                                        assert -ma*F[b]*Vb+mb*F[a]*U==(d1-d0)*F[a]*F[b]*U*Vb
                                                    H=(e1-e0)/(d0-d1)
                                                    S0=d0*H+e0
                                                S1=zero
                                            else:
                                                db,eb=line(b,Vb)
                                                dz,ez=line(zmark,Vz)
                                                sep=one*(zmark-b)
                                                assert sep!=zero
                                                d1=(dz-db)/sep
                                                e1=(ez-eb)/sep
                                                d0=db-b*d1
                                                e0=eb-b*e1
                                                if same:
                                                    H=moment[a]*U*marked[a]
                                                    # Two physical amplitudes at their shared
                                                    # label must still satisfy the sum relation.
                                                    hold=((1-A[a])*H-moment[a]*(U+marked[a]-1))/F[a]
                                                    assert hold==(d0+a*d1)*H+e0+a*e1
                                                else:
                                                    da,ea=line(a,U)
                                                    den=da-(d0+a*d1)
                                                    assert den!=zero
                                                    H=(e0+a*e1-ea)/den
                                                    if direct:
                                                        # The determinant of the three actual
                                                        # equations before any line divisions.
                                                        mat=[((1-A[j])*u-1,-F[j]*u,-F[j]*u*j)
                                                             for j,u in ((a,U),(b,Vb),(zmark,Vz))]
                                                        (i,j,k),(l,m0,n),(o,r,s)=mat
                                                        dt=i*(m0*s-n*r)-j*(l*s-n*o)+k*(l*r-m0*o)
                                                        assert dt==(F[a]*U)*(F[b]*Vb)*(F[zmark]*Vz)*sep*den
                                                S0=d0*H+e0
                                                S1=d1*H+e1
                                            lead=S1 if double else S0
                                            assert H!=zero and lead!=zero
                                            eq=lambda rho,u: ((1-A[rho])*u-1)*H-F[rho]*u*(S0+rho*S1)==moment[rho]*u*(u-1)
                                            assert eq(a,U) and all(eq(j,u) for j,u in marked.items())
                                            hull=H*Qint+(S0+S1*X)*W
                                            assert hull.degree()==(4 if double else 3) and hull[hull.degree()]==lead
                                            assert all(hull(x)*B(x)==H*c[x] for x in homes)
                                            # One genuine fourth in the one-regular bank.
                                            cnt["pure"]+=count
                                            r_hull=hull.compose(1-X)
                                            assert r_hull.degree()==hull.degree()
                                            assert r_hull[r_hull.degree()]==(lead if double else -lead)
                                            assert checked_coprime(ereg,r_hull)
                                            cnt["reg"]+=count
                                            for j in marks:
                                                if j in marked:continue
                                                C4=next_mark(deg,right,one*(1-j))
                                                if j==a:
                                                    mate=H/(moment[j]*U)
                                                    assert eq(j,mate)
                                                    if direct:
                                                        tau=A[j]+F[j]*(S0+j*S1)/H
                                                        assert (mate-1)*(U-1)==tau*mate*U
                                                    assert C4(mate)!=zero
                                                    cnt["mate"]+=count
                                                else:
                                                    sm=1+((1-A[j])*H-F[j]*(S0+j*S1))/moment[j]
                                                    qp=X*X-sm*X+H/moment[j]
                                                    assert checked_coprime(C4,qp)
                                                    cnt["other"]+=count
    keys=("rbr","same","diff","pure","reg","mate","other")
    assert tuple(census[False][k] for k in keys)==(7200,14400,28800,43200,43200,28800,57600)
    assert tuple(census[True][k] for k in keys)==(4800,19200,9600,28800,28800,9600,19200)
    print(p,"regular-third: 7200 paired; 14400 shared / 28800 distinct; 43200 pure and regular,"
          " 28800 mate and 57600 other-mark rejections; max extension",census[False]["maxdeg"])
    print(p,"distinct-mark third: 4800 paired; 19200 shared / 9600 all distinct; 28800 pure and regular,"
          " 9600 mate and 19200 other-mark rejections; max extension",census[True]["maxdeg"])
