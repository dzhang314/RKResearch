#!/usr/bin/env python3
"""Actual 3+1 with RAR (quartic) or RAA (quintic) interior pencil."""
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
    def fourth_mark(d,info,mark):
        L=field(d); X,O,Z=L([0,1]),L([1]),L([])
        a,b,z,ph,T,e,p4=info
        assert T(mark)!=Z[0] and p4(mark)!=Z[0]
        t=X*T(mark)
        F=p4(mark)*(I(L,ph)(mark)-t*(mark-e(mark)))+(t-ph(mark))*(I(L,p4)(mark)-t*(e(mark)-z))
        assert F.degree()<=2
        return F

    @lru_cache(None)
    def fifth(d,h3,info,mark,U,marks):
        L=field(d); X,O,Z=L([0,1]),L([1]),L([])
        one,zero=O[0],Z[0]
        a,b,z,ph,T,e,p4=info
        rows=(a,b,z,mark)
        ratios=tuple(T(x) for x in rows[:3])+(T(mark)*U,)
        assert zero not in ratios and p4(mark)!=zero
        k=(ratios[3]-ph(mark))/p4(mark)
        W4=ph+k*p4
        p5=(X-mark)*p4
        Jw,Jp=I(L,W4),I(L,p5)
        v0=X-e+k*(e-z)
        v1=Z
        for i,x in enumerate(rows):
            num=O;den=one
            for j,y in enumerate(rows):
                if i!=j:num*=X-y;den*=x-y
            assert den!=zero
            v1+=num*(Jp(x)/(ratios[i]*den))
        assert all(W4(x)==q and v0(x)*q==Jw(x) and v1(x)*q==Jp(x) for x,q in zip(rows,ratios))
        if direct:
            dd=[Jp(x)/t for x,t in zip(rows,ratios)]
            for k in range(1,4):
                for j in reversed(range(k,4)):
                    dd[j]=(dd[j]-dd[j-1])/(rows[j]-rows[j-k])
            P=Z
            for j in reversed(range(4)):P=P*(X-rows[j])+dd[j]
            assert P==v1
        R=p5*(Jw-T*v0)+(T-W4)*(Jp-T*v1)
        E,rem=divmod(R,h3*h3)
        assert rem.is_zero() and E.degree()<=4
        opts={}
        for j in marks:
            t=X*T(j)
            assert p5(j)!=zero and T(j)!=zero
            F=p5(j)*(Jw(j)-t*v0(j))+(t-W4(j))*(Jp(j)-t*v1(j))
            assert F.degree()<=2
            opts[j]=F
        return v1(0),E,opts

    def det3(q):
        a,b,c=q[0];r,s,t=q[1];x,y,z=q[2]
        return a*(s*z-t*y)-r*(b*z-c*y)+x*(b*t-c*s)

    def eu_res(f,g,zero,one):
        """Ordinary resultant by Euclidean remainders, independent of multiplication norms."""
        out=one
        while True:
            if f.is_zero() or g.is_zero():return zero
            d,e=f.degree(),g.degree()
            if e==0:return out*g[0]**d
            h=f%g
            if h.is_zero():return zero
            out*=g[e]**(d-h.degree())
            if d*e%2:out=-out
            f,g=g,h

    def padded_res(f,g,m,n,zero,one):
        """The declared (m,n) resultant, including homogeneous-degree losses."""
        d,e=f.degree(),g.degree()
        if (d<m and e<n) or f.is_zero() or g.is_zero():return zero
        if d==m:
            lc=f[m]**(n-e)
        else:
            lc=(-1)**((m-d)*n)*g[n]**(m-d)
        return lc*eu_res(f,g,zero,one)

    def interp_samples(L,vals):
        X,O,Z=L([0,1]),L([1]),L([])
        ans,basis=Z,O
        seq=list(vals)
        for i in range(len(vals)):
            ans+=seq[0]*basis
            seq=[b-a for a,b in zip(seq,seq[1:])]
            if i+1<len(vals):
                basis*= (X-i)*inv(i+1)
        assert all(ans(i)==v for i,v in enumerate(vals))
        return ans

    def det_field(cols,zero,one):
        # A direct determinant using row operations on the multiplication
        # matrix, independent of the Euclidean polynomial resultant.
        n=len(cols)
        a=[list(row) for row in zip(*cols)]
        out=one
        for j in range(n):
            ii=next((i for i in range(j,n) if a[i][j]!=zero),None)
            if ii is None:return zero
            if ii!=j:
                a[ii],a[j]=a[j],a[ii]
                out=-out
            piv=a[j][j]
            out*=piv
            if j+1<n:
                recip=one/piv
                for i in range(j+1,n):
                    if a[i][j]!=zero:
                        k=a[i][j]*recip
                        for l in range(j+1,n):a[i][l]-=k*a[j][l]
        return out

    def norm_clock(L,f,h0,h1,m,n):
        # Normalize f only after its declared leading coefficient is paid.
        X,O,Z=L([0,1]),L([1]),L([])
        z,o=Z[0],O[0]
        assert f.degree()<=m and max(h0.degree(),h1.degree())<=n
        if f.degree()<m:
            vals=[padded_res(f,h0+h1*s,m,n,z,o) for s in range(m+1)]
            P=interp_samples(L,vals)
            if direct:assert P(m+1)==padded_res(f,h0+h1*(m+1),m,n,z,o)
            return P
        fm=f/f[m]
        A,B=h0%f,h1%f
        if m==4:
            q=[L([fm[j]]) for j in range(m)]
            v=[L([A[j],B[j]]) for j in range(m)]
            cs=[v]
            for _ in range(m-1):
                v=[-q[0]*v[-1]]+[v[j-1]-q[j]*v[-1] for j in range(1,m)]
                cs.append(v)
            P=sum((-1)**j*cs[j][0]*det3([v[1:] for i,v in enumerate(cs) if i!=j])
                  for j in range(m))
            if direct:
                assert all(P(s)==eu_res(fm,h0+h1*s,z,o) for s in range(m+1))
        else:
            assert m==6
            samples=[eu_res(fm,h0+h1*s,z,o) for s in range(m+1)]
            P=interp_samples(L,samples)
            if direct:
                def cols(v):
                    q=[fm[j] for j in range(m)]
                    C=[v]
                    for _ in range(m-1):
                        v=[-q[0]*v[-1]]+[v[j-1]-q[j]*v[-1] for j in range(1,m)]
                        C.append(v)
                    return C
                C,D=cols([A[j] for j in range(m)]),cols([B[j] for j in range(m)])
                for t,val in enumerate(samples):
                    E=[[u+t*v for u,v in zip(c,d)] for c,d in zip(C,D)]
                    assert det_field(E,z,o)==val
        assert P.degree()<=m
        return P

    def other_gate(L,f,s,p0):
        # Norm of f against the true monic quadratic Y²-sY+p0.
        A=f[0]-f[2]*p0
        B=f[1]+f[2]*s
        P=A*A+B*(s*f[0]+p0*f[1])
        assert P.degree()<=2
        if direct:
            one,zero=L([1])[0],L([])[0]
            assert all(P(t)==eu_res(L([p0(t),-s(t),one]),f,zero,one) for t in range(3))
        return P

    from collections import Counter
    census={False:Counter(),True:Counter()}
    for homes,(wc,fs) in data.items():
        rev=tuple(sorted((1-x)%p for x in homes))
        marks=tuple(x for x in grid if x not in homes)
        for b in marks:
            yb=(1-b)%p
            for j2 in (None,)+tuple(j for j in marks if j!=b):
                double=j2 is not None
                cnt=census[double]
                y2=None if j2 is None else (1-j2)%p
                gs=one_data[rev,yb] if not double else [(mark_pair_data[yb,y2],1)]
                for f,mf in fs:
                    for g,mg in gs:
                        deg=2*lcm(len(f)-1,len(g)-1)
                        cnt["maxdeg"]=max(cnt["maxdeg"],deg)
                        L=field(deg)
                        X,O,Z=L([0,1]),L([1]),L([])
                        one,zero=O[0],Z[0]
                        W=L(list(wc))
                        M={x:(one/c[x])*W(x)**2 for x in marks}
                        assert all(v!=zero for v in M.values())
                        for hleft,ml,left in profiles(deg,homes,f):
                            lquad={a:fourth_mark(deg,left,one*a) for a in marks}
                            assert all(q.degree()==2 for q in lquad.values())
                            lr={a:exact_roots(lquad[a]/lquad[a][2],X,O,zero) for a in marks}
                            for hright,mr,right,Vb,V2,er in right_profiles(deg,rev,yb,y2,g):
                                B=(-1 if double else 1)*hleft*hright.compose(1-X)
                                assert B.degree()==(4 if double else 5) and B[B.degree()]==one
                                assert all(B(j)!=zero for j in homes+marks)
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
                                mul=mf*mg*ml*mr
                                cnt["rbr"]+=mul
                                observed={b:Vb}
                                if double:observed[j2]=V2
                                rights={j:fourth_mark(deg,right,one*(1-j)) for j in marks if j not in observed}
                                for a in marks:
                                    same=a in observed
                                    for U,mu in lr[a]:
                                        count=mul*mu
                                        cnt["same" if same else "diff"]+=count
                                        assert U!=zero
                                        H=M[a]*U*observed[a]*O if same else X
                                        def line(j,u):
                                            assert u!=zero
                                            return (((1-A[j])*u-1)*H-M[j]*u*(u-1))/(F[j]*u)
                                        if not double:
                                            if same:
                                                S1=X
                                                S0=((1-A[a])*H-M[a]*(U+Vb-1))/F[a]-a*X
                                            else:
                                                la,lb=line(a,U),line(b,Vb)
                                                S1=(lb-la)/(b-a)
                                                S0=la-a*S1
                                            S2=Z
                                        elif same:
                                            lb,lc=line(b,Vb),line(j2,V2)
                                            s1=(lc-lb)/(j2-b)
                                            s0=lb-b*s1
                                            S0=s0+b*j2*X
                                            S1=s1-(b+j2)*X
                                            S2=X
                                        else:
                                            obs={a:U,**observed}
                                            S0,S1,S2=Z,Z,Z
                                            for j,u in obs.items():
                                                num=O;den=one
                                                for n in obs:
                                                    if j!=n:num*=X-n;den*=j-n
                                                assert den!=zero
                                                comp=line(j,u)/den
                                                S0+=num[0]*comp; S1+=num[1]*comp; S2+=num[2]*comp
                                        for j,u in {**observed,a:U}.items():
                                            assert line(j,u)==S0+j*S1+j*j*S2
                                        if same:assert line(a,observed[a])==S0+a*S1+a*a*S2
                                        assert all(t.degree()<=1 for t in (H,S0,S1,S2))
                                        h0=H[0]*Qint+(S0[0]+S1[0]*X+S2[0]*X*X)*W
                                        h1=H[1]*Qint+(S0[1]+S1[1]*X+S2[1]*X*X)*W
                                        assert all(h0(x)*B(x)==H[0]*c[x] and h1(x)*B(x)==H[1]*c[x] for x in homes)
                                        pure,el,ls=fifth(deg,hleft,left,one*a,U,tuple(j for j in marks if j!=a))
                                        assert pure!=zero
                                        cnt["pure"]+=2*count
                                        dl,dr=4,6 if double else 4
                                        ni=5 if double else 4
                                        if el.degree()<dl:cnt["ldrop"]+=count
                                        if er.degree()<dr:cnt["rdrop"]+=count
                                        leftg=[("regular",None,dl,norm_clock(L,el,h0,h1,dl,ni))]
                                        rightg=[("regular",None,dr,norm_clock(L,er,h0.compose(1-X),h1.compose(1-X),dr,ni))]

                                        def mark_gate(j,f,opp):
                                            if j in opp:
                                                Y=H/(M[j]*opp[j])
                                                P=f[0]+f[1]*Y+f[2]*Y*Y
                                                assert P.degree()<=2
                                                if direct:assert P==f.compose(Y)
                                                return ("mate",j,2,P)
                                            ss=1+((1-A[j])*H-F[j]*(S0+j*S1+j*j*S2))/M[j]
                                            pp=H/M[j]
                                            return ("other",j,2,other_gate(L,f,ss,pp))
                                        leftg += [mark_gate(j,f,observed) for j,f in ls.items()]
                                        rightg += [mark_gate(j,f,{a:U}) for j,f in rights.items()]
                                        assert len(leftg)==3 and len(rightg)==(2 if double else 3)
                                        cnt["placements"]+=len(leftg)*len(rightg)*count
                                        for kl,jl,dl,fl in leftg:
                                            for kr,jr,dr,fr in rightg:
                                                assert fl.degree()<=dl and fr.degree()<=dr
                                                assert fl.degree()==dl or fr.degree()==dr
                                                if fl.degree()<dl or fr.degree()<dr:
                                                    cnt["single_drop"]+=count
                                                    assert double and same and kl=="mate" and fl.degree()==0 and fr.degree()==dr
                                                common=fl.gcd(fr)
                                                assert common.degree()==0
                                                if direct:assert (eu_res(fl,fr,zero,one)!=zero)==(common.degree()==0)
    keys=("rbr","same","diff","pure","placements","single_drop")
    assert tuple(census[False][k] for k in keys)==(3600,7200,14400,43200,194400,0)
    assert tuple(census[True][k] for k in keys)==(2400,9600,4800,28800,86400,19200)
    print(p,"RAR: 3600 paired; 7200 shared / 14400 distinct; 43200 pure guards; 194400 weighted pairs;"
          " clock drops",census[False]["ldrop"],census[False]["rdrop"],"no single gate drops;",
          "max extension",census[False]["maxdeg"])
    print(p,"RAA: 2400 paired; 9600 shared / 4800 distinct; 28800 pure guards; 86400 weighted pairs;"
          " clock drops",census[True]["ldrop"],census[True]["rdrop"],
          "19200 constant mate drops paired with full leading; max extension",census[True]["maxdeg"])
