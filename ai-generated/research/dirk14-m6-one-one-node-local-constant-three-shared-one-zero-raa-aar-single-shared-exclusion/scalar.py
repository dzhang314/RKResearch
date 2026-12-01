#!/usr/bin/env python3
"""Original 1+0 RAA × AAR: single-shared actual regular fourth and next fifth."""
from itertools import combinations
from functools import lru_cache
from math import isqrt, lcm
from sys import argv
from flint import nmod_poly,fq_default_poly_ctx,fmpz_mod_poly_ctx

assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
D=[1,-27,225,-825,1485,-1287,429]

for p in (202751,202987):
    assert p>13 and 429%p and all(p%i for i in range(2,isqrt(p)+1))
    Dy=nmod_poly(D,p);V=nmod_poly([0,1],p);MF=fmpz_mod_poly_ctx(p)
    grid=[x for x in range(p) if int(Dy(x))==0]
    assert len(grid)==6 and 0 not in grid and 1 not in grid
    g=nmod_poly([429],p)
    for a in grid:g*=V-a
    assert g==Dy

    inv=lambda n:pow(n%p,-1,p)
    def fixed_value(x):
        num,rem=divmod(Dy,V-x);assert rem.is_zero()
        num*=V*(V-1)
        s=sum(int(num[j])*inv(j+1) for j in range(num.degree()+1))%p
        assert s!=0
        return x*(x-1)*inv(s)%p
    c={a:fixed_value(a) for a in grid}
    missing={}
    for homes in combinations(grid,3):
        wc=nmod_poly([1],p)
        for x in homes:wc*=V-x
        missing[homes]=tuple(map(int,wc.coeffs()))
    assert len(missing)==20

    @lru_cache(None)
    def field(d):
        L=fq_default_poly_ctx(p,d)
        m=MF(list(map(int,L.base_field().modulus().coeffs())))
        assert m.degree()==d and m.is_monic() and m.is_irreducible()
        return L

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

    pair={}
    for b in grid:
        for z in grid:
            if b==z:continue
            q=(b+z)*V*V+(b*b-4*b*z)*V+z*b*b
            guard=V*(V-b)*(V-z)*(V-2*b)*(2*V-b)*(V+b)*(3*V*V-7*b*V+3*b*b)
            for fixed in grid:guard*=V-fixed
            assert q.degree()==2 and q.gcd(guard).degree()==0
            q*=inv(int(q[2]))
            pair[b,z]=tuple(map(int,q.coeffs()))
    assert len(pair)==30

    @lru_cache(None)
    def raa(d,homes,first,second,factor=None):
        L=field(d); X,O,Z=L([0,1]),L([1]),L([])
        one,zero=O[0],Z[0]
        W=L(list(missing[homes]))
        b,z=one*first,one*second
        out=[]
        for a,ma in exact_roots(L(list(pair[first,second] if factor is None else factor)),X,O,zero):
            assert a!=zero and a!=b and a!=z and b!=zero and z!=zero and b!=z
            assert W(a)!=zero and W(b)!=zero and W(z)!=zero
            p3=X*(X-a)*(X-b)
            p4=(X-z)*p3
            ph=I(L,p3);p1=I(L,X*p3)
            assert ph(a)!=zero and ph(b)!=zero and ph(z)!=zero
            e1=(p1(b)/ph(b)-p1(a)/ph(a))/(b-a)
            e0=p1(a)/ph(a)-a*e1
            assert e0!=z
            e=L([e0,e1])
            assert all(p1(j)==ph(j)*e(j) for j in (a,b,z))
            T=W*(ph(a)/W(a))
            Vb,Vz=ph(b)/T(b),ph(z)/T(z)
            assert Vb!=zero and Vz!=zero
            hreg=X-a
            regular=p4*(I(L,ph)-T*(X-e))+(T-ph)*(I(L,p4)-T*(e-z))
            co,rr=divmod(regular,hreg*hreg)
            assert rr.is_zero() and co.degree()<=6
            out.append((ma,Vb,Vz,(hreg,z,ph,T,e,p4),co))
        return out

    @lru_cache(None)
    def fourth_mark(d,info,mark):
        L=field(d); X,O,Z=L([0,1]),L([1]),L([])
        h2,z,ph,T,e,p4=info
        assert T(mark)!=Z[0] and p4(mark)!=Z[0]
        t=X*T(mark)
        F=p4(mark)*(I(L,ph)(mark)-t*(mark-e(mark)))+(t-ph(mark))*(I(L,p4)(mark)-t*(e(mark)-z))
        assert F.degree()<=2
        return F

    @lru_cache(None)
    def aar(d,homes,first,second):
        K=field(d);X,O,Z=K([0,1]),K([1]),K([])
        one,zero=O[0],Z[0]
        w=K(list(missing[homes]))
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
        return hreg,(hreg,z,ph,T,e,p4),am1,am2,q

    def rational_right(d,homes,first,second):
        hreg,info,A,B,q=aar(d,homes,first,second)
        return [(1,A,B,info,q)]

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

    # Both actual fourth marks are a previously observed opposite mate.
    from collections import Counter
    cnt=Counter()
    K=field(2);X,O,Z=K([0,1]),K([1]),K([])
    one,zero=O[0],Z[0]
    for homes,wc in missing.items():
        rev=tuple(sorted((1-x)%p for x in homes))
        marks=tuple(j for j in grid if j not in homes)
        W=K(list(wc))
        M={k:W(k)**2/c[k] for k in marks}
        assert all(v!=zero for v in M.values())
        for common in marks:
            for onlyleft in marks:
                if onlyleft==common:continue
                onlyright=next(k for k in marks if k not in (common,onlyleft))
                for a,j in ((common,onlyleft),(onlyleft,common)):
                    for b,z in ((common,onlyright),(onlyright,common)):
                        yb,yz=(1-b)%p,(1-z)%p
                        for ml,Ua,Uj,left,fl in raa(2,homes,a,j):
                            U={a:Ua,j:Uj}
                            qm=fourth_mark(2,left,one*onlyright)
                            for mr,Vb,Vz,right,fr in rational_right(2,rev,yb,yz):
                                Vobs={b:Vb,z:Vz}
                                qn=fourth_mark(2,right,one*(1-onlyleft))
                                H=M[common]*U[common]*Vobs[common]
                                assert H!=zero
                                for f0,k,u in ((qm,onlyright,Vobs[onlyright]),(qn,onlyleft,U[onlyleft])):
                                    den=M[k]*u
                                    assert den!=zero
                                    v=f0(H/den)
                                    assert v!=zero
                                    if direct:
                                        num=f0[0]*den**2+f0[1]*H*den+f0[2]*H*H
                                        assert num!=zero and v*den**2==num
                                cnt["early"]+=ml*mr
    assert cnt["early"]==960
    print(p,"960 paired early histories; both actual fourths are forced weighted regular by 1920 guarded mate contacts and pure tests")
    initial={}
    for labs,co in pair.items():
        q=nmod_poly(list(co),p)
        lc,fs=q.factor()
        back=nmod_poly([int(lc)],p)
        for f,m in fs:
            nf=MF(list(map(int,f.coeffs())))
            assert nf.is_monic() and nf.is_irreducible()
            back*=f**m
        assert back==q and q.degree()==2
        initial[labs]=[(tuple(map(int,f.coeffs())),m) for f,m in fs]

    @lru_cache(None)
    def degree_counts(homes,a,j,factor):
        K=field(2)
        one=K([1])[0]
        prior=None
        for ma,ua,uj,lf,q0 in raa(2,homes,a,j,factor):
            assert q0.degree()==6
            q=q0/q0[6]
            lead,fs=q.factor()
            assert lead==one
            back=K([1])
            cur=Counter()
            for f,m in fs:
                assert f.is_monic() and f.is_irreducible()
                back*=f**m
                cur[f.degree()]+=f.degree()*m
            assert q==back and sum(cur.values())==6
            if prior is None:prior=cur
            else:assert prior==cur
        assert prior is not None
        return tuple(sorted(prior.items()))

    @lru_cache(None)
    def fifth(d,info,first_mark,m,remaining):
        L=field(d); X,O,Z=L([0,1]),L([1]),L([])
        one,zero=O[0],Z[0]
        hreg,z,ph,T,e,p4=info
        a=-hreg[0];b=one*first_mark
        rows=(a,b,z,m)
        assert all(x!=y for x,y in combinations(rows,2))
        assert m!=zero and T(m)!=zero and p4(m)!=zero
        k=(T(m)-ph(m))/p4(m)
        W4=ph+k*p4
        v0=X-e+k*(e-z)
        hr=hreg*(X-m)
        h4=hr*(X-b)*(X-z)
        p5=X*h4
        assert p5==(X-m)*p4
        Jw,Jp=I(L,W4),I(L,p5)
        assert (v0*W4-Jw)%h4==Z
        g,u,v=W4.xgcd(h4)
        assert g==O and u*W4+v*h4==O
        v1=(u*Jp)%h4
        assert (v1*W4-Jp)%h4==Z and v1.degree()<=3
        if direct:
            vals=[Jp(r)/W4(r) for r in rows]
            for k0 in range(1,4):
                for n0 in reversed(range(k0,4)):
                    vals[n0]=(vals[n0]-vals[n0-1])/(rows[n0]-rows[n0-k0])
            comp=Z
            for n in reversed(range(4)):comp=comp*(X-rows[n])+vals[n]
            assert v1==comp
        F=p5*(Jw-T*v0)+(T-W4)*(Jp-T*v1)
        cof,rem=divmod(F,hr*hr)
        assert rem.is_zero() and cof.degree()<=6
        assert p5(remaining)!=zero and T(remaining)!=zero
        Y=X*T(remaining)
        q=p5(remaining)*(Jw(remaining)-Y*v0(remaining))+(Y-W4(remaining))*(Jp(remaining)-Y*v1(remaining))
        assert q.degree()<=2
        return v1(0),cof,q

    for homes,wc in missing.items():
        rev=tuple(sorted((1-x)%p for x in homes))
        marks=tuple(j for j in grid if j not in homes)
        for common in marks:
            for onlyleft in marks:
                if onlyleft==common:continue
                onlyright=next(j for j in marks if j not in (common,onlyleft))
                for a,j in ((common,onlyleft),(onlyleft,common)):
                    for b,z in ((common,onlyright),(onlyright,common)):
                        yb,yz=(1-b)%p,(1-z)%p
                        for f,mf in initial[a,j]:
                            for k,expected in degree_counts(homes,a,j,f):
                                d=2*k
                                L=field(d);X,O,Z=L([0,1]),L([1]),L([])
                                one,zero=O[0],Z[0]
                                cnt["maxdeg"]=max(cnt["maxdeg"],d)
                                divs=[i for i in range(1,k) if k%i==0]
                                W=L(list(wc))
                                J=O
                                for t in marks:J*=X-t
                                h1=W*J
                                assert h1==L(D)/429 and h1.compose(1-X)==h1
                                M={t:W(t)**2/c[t] for t in marks}
                                assert all(v!=zero for v in M.values())
                                for ml,Ua,Uj,left,el4 in raa(d,homes,a,j,f):
                                    U={a:Ua,j:Uj}
                                    assert el4.degree()==6
                                    rootct=0
                                    for m,mm in el4.roots():
                                        assert el4(m)==zero and m.frobenius(d)==m
                                        if any(m.frobenius(2*i)==m for i in divs):continue
                                        rootct+=mm
                                        assert m!=zero and all(m!=v for v in grid)
                                        pure,el,ql=fifth(d,left,a,m,one*onlyright)
                                        assert pure!=zero
                                        for mr,Vb,Vz,right,er in rational_right(d,rev,yb,yz):
                                            count=mf*ml*mm*mr
                                            cnt["paid"]+=count
                                            cnt["pure5"]+=count
                                            Vobs={b:Vb,z:Vz}
                                            H=M[common]*U[common]*Vobs[common]
                                            assert H!=zero
                                            B=-left[0]*(X-m)*right[0].compose(1-X)
                                            assert B.degree()==3 and B[3]==one
                                            assert all(B(t)!=zero for t in homes+marks)
                                            Q=Z
                                            for n,t in enumerate(homes):
                                                num=O;den=1
                                                for i,l in enumerate(homes):
                                                    if i!=n:num*=X-l;den=den*(t-l)%p
                                                Q+=num*(c[t]*inv(den)/B(t))
                                            assert Q.degree()<=2 and all(Q(t)*B(t)==one*c[t] for t in homes)
                                            A={t:B(t)*Q(t)/c[t] for t in marks}
                                            F={t:B(t)*W(t)/c[t] for t in marks}
                                            assert all(v!=zero for v in F.values())
                                            def line(t,u):
                                                assert u!=zero
                                                return (((1-A[t])*u-1)*H-M[t]*u*(u-1))/(F[t]*u)
                                            obs={**U,**Vobs}
                                            assert len(obs)==3
                                            S=Z
                                            for t,u in obs.items():
                                                num=O;den=one
                                                for l in obs:
                                                    if t!=l:num*=X-l;den*=t-l
                                                assert den!=zero
                                                S+=num*(line(t,u)/den)
                                            assert S.degree()<=2
                                            assert all(S(t)==line(t,u) for t,u in U.items())
                                            assert all(S(t)==line(t,u) for t,u in Vobs.items())
                                            h0=H*Q+W*S
                                            assert all(h0(t)*B(t)==H*c[t] for t in homes)
                                            den=M[onlyright]*Vobs[onlyright]
                                            assert den!=zero
                                            lead=ql(H/den)
                                            assert lead!=zero
                                            if direct:
                                                res=ql[0]*den**2+ql[1]*H*den+ql[2]*H**2
                                                assert res!=zero and res==lead*den**2
                                            gl=norm_clock(L,el,h0,h1,6,6)
                                            gr=norm_clock(L,er,h0.compose(1-X),h1,6,6)
                                            for pol,g0 in ((el,gl),(er,gr)):
                                                diag=one
                                                for t in grid:diag*=pol(t)
                                                if pol.degree()==6:diag/=pol[6]**6
                                                assert diag==g0[6] and diag!=zero and g0.degree()==6
                                            assert gl.gcd(gr).degree()==0
                                            if direct:assert eu_res(gl,gr,zero,one)!=zero
                                            cnt["leading"]+=2*count
                                            cnt["regularpairs"]+=count
                                            cnt["mate5"]+=count
                                    assert rootct==expected
    keys=("paid","pure5","leading","regularpairs","mate5","maxdeg")
    assert tuple(cnt[k] for k in keys)==(5760,5760,11520,5760,5760,12)
    print(p,"5760 reconstructed true regular fourths; 5760 pure fifth and 5760 constant marked fifth rejects;"
          " 11520 fixed-sextic leading products and 5760 regular pairs; max extension 12")
