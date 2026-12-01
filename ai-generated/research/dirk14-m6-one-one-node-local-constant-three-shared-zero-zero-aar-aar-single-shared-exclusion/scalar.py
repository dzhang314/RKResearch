#!/usr/bin/env python3
"""Original 0+0, distinct marked pairs: realize a true fourth and compare two independent nexts."""
from collections import Counter
from itertools import combinations
from functools import lru_cache
from math import isqrt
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
        assert (2*a-b)*(2*b-a)*(3*a*a-7*a*b+3*b*b)!=zero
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
        assert q.degree()==6
        return a,b,(hreg,z,ph,T,e,p4),am1,am2,q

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

    def norm_clock(L,f,h0,h1):
        """Padded (6,6) quotient-free resultant in the single projective fit scalar."""
        X,O,Z=L([0,1]),L([1]),L([])
        z,o=Z[0],O[0]
        assert f.degree()<=6 and max(h0.degree(),h1.degree())<=6
        samples=[padded_res(f,h0+h1*s,6,6,z,o) for s in range(7)]
        P=interp_samples(L,samples)
        if direct and f.degree()==6:
            fm=f/f[6]
            A,B=h0%fm,h1%fm
            def cols(g):
                q=[fm[j] for j in range(6)]
                v=[g[j] for j in range(6)]
                C=[v]
                for _ in range(5):
                    v=[-q[0]*v[-1]]+[v[j-1]-q[j]*v[-1] for j in range(1,6)]
                    C.append(v)
                return C
            C,D=cols(A),cols(B)
            for t,val in enumerate(samples):
                E=[[u+t*v for u,v in zip(c,d)] for c,d in zip(C,D)]
                assert f[6]**6*det_field(E,z,o)==val
        elif direct:
            # Independent full homogeneous determinant even when a clock degree falls.
            for t,val in enumerate(samples):
                h=h0+t*h1
                cols=[[f[i-j] if 0<=i-j<=6 else z for i in range(12)]
                      for j in range(6)]
                cols+=[[h[i-j] if 0<=i-j<=6 else z for i in range(12)]
                       for j in range(6)]
                assert det_field(cols,z,o)==val
        assert P.degree()<=6
        return P

    @lru_cache(None)
    def fifth(d,info,a,b,m,remaining):
        L=field(d); X,O,Z=L([0,1]),L([1]),L([])
        one,zero=O[0],Z[0]
        hreg,z,ph,T,e,p4=info
        rows=(a,b,z,m)
        assert all(x!=y for x,y in combinations(rows,2))
        assert m!=zero and T(m)!=zero and p4(m)!=zero
        k=(T(m)-ph(m))/p4(m)
        W4=ph+k*p4
        v0=X-e+k*(e-z)
        hr=hreg*(X-m)
        h4=hr*(X-a)*(X-b)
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

    def early_pairs():
        # x marks are labels in the actual forward coordinate, y=1-x.
        for homes,wc in missing.items():
            rev=tuple(sorted((1-x)%p for x in homes))
            marks=tuple(j for j in grid if j not in homes)
            for common in marks:
                for onlyleft in marks:
                    if onlyleft==common:continue
                    onlyright=next(k for k in marks if k not in (common,onlyleft))
                    for a,b in ((common,onlyleft),(onlyleft,common)):
                        for c0,d0 in ((common,onlyright),(onlyright,common)):
                            yield homes,wc,rev,marks,common,onlyleft,onlyright,a,b,c0,d0

    def nonzero_mate(L,f,H,den):
        z=L([])[0]
        assert den!=z
        v=f(H/den)
        assert v!=z
        if direct:
            num=f[0]*den**2+f[1]*H*den+f[2]*H*H
            assert num!=z and v*den**2==num

    cnt=Counter()
    K=field(1);X,O,Z=K([0,1]),K([1]),K([])
    one,zero=O[0],Z[0]
    for homes,wc,rev,marks,common,lo,ro,a,b,j,k in early_pairs():
        W=K(list(wc))
        M={t:W(t)**2/c[t] for t in marks}
        ax,bx,left,U_a,U_b,fl=aar(1,homes,a,b)
        ay,by,right,V_j,V_k,fr=aar(1,rev,(1-j)%p,(1-k)%p)
        U,Vobs={a:U_a,b:U_b},{j:V_j,k:V_k}
        assert all(v!=zero for v in M.values())
        H=M[common]*U[common]*Vobs[common]
        assert H!=zero
        nonzero_mate(K,fourth_mark(1,left,one*ro),H,M[ro]*Vobs[ro])
        nonzero_mate(K,fourth_mark(1,right,one*(1-lo)),H,M[lo]*U[lo])
        cnt["early"]+=1
        cnt["mate4"]+=2
        cnt["pure4"]+=2
    assert (cnt["early"],cnt["mate4"],cnt["pure4"])==(480,960,960)
    print(p,"480 rational paired early histories; their two actual fourths are regular (960 mate and 960 pure guards)")

    @lru_cache(None)
    def degree_counts(homes,a,b):
        ax,bx,left,U_a,U_b,f=aar(1,homes,a,b)
        assert f.degree()==6
        lc,fs=f.factor()
        assert lc==f[6] and lc!=zero
        back=K([lc])
        degs=Counter()
        for q,m in fs:
            assert q.is_monic() and q.is_irreducible()
            back*=q**m
            degs[q.degree()]+=q.degree()*m
        assert f==back and sum(degs.values())==6
        return tuple(sorted(degs.items()))

    for homes,wc,rev,marks,common,lo,ro,a,b,j,k in early_pairs():
        for d,expected in degree_counts(homes,a,b):
            L=field(d);X,O,Z=L([0,1]),L([1]),L([])
            one,zero=O[0],Z[0]
            cnt["maxdeg"]=max(cnt["maxdeg"],d)
            divs=[i for i in range(1,d) if d%i==0]
            W=L(list(wc))
            J=O
            for t in marks:J*=X-t
            h1=W*J
            assert h1==L(D)/429 and h1.compose(1-X)==h1
            M={t:W(t)**2/c[t] for t in marks}
            assert all(v!=zero for v in M.values())
            ax,bx,left,U_a,U_b,fl=aar(d,homes,a,b)
            ay,by,right,V_j,V_k,fr=aar(d,rev,(1-j)%p,(1-k)%p)
            U,Vobs={a:U_a,b:U_b},{j:V_j,k:V_k}
            H=M[common]*U[common]*Vobs[common]
            assert H!=zero and fl.degree()==6
            rootct=0
            for m,mm in fl.roots():
                assert fl(m)==zero and m.frobenius(d)==m
                if any(m.frobenius(i)==m for i in divs):continue
                rootct+=mm
                assert m!=zero and all(m!=v for v in grid)
                pure,el,ql=fifth(d,left,ax,bx,m,one*ro)
                assert pure!=zero
                nonzero_mate(L,ql,H,M[ro]*Vobs[ro])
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
                gl=norm_clock(L,el,h0,h1)
                gr=norm_clock(L,fr,h0.compose(1-X),h1)
                for pol,g0 in ((el,gl),(fr,gr)):
                    diag=one
                    for t in grid:diag*=pol(t)
                    assert diag==g0[6] and diag!=zero and g0.degree()==6
                assert gl.gcd(gr).degree()==0
                if direct:assert eu_res(gl,gr,zero,one)!=zero
                cnt["leading"]+=2*mm
                cnt["regularpairs"]+=mm
                cnt["mate5"]+=mm
                cnt["pure5"]+=mm
                cnt["paid"]+=mm
            assert rootct==expected
    keys=("paid","pure5","leading","regularpairs","mate5","maxdeg")
    assert tuple(cnt[k] for k in keys)==(2880,2880,5760,2880,2880,6)
    print(p,"2880 reconstructed actual regular fourths; 2880 pure fifth and 2880 constant marked fifth rejects;"
          " 5760 full sextic leading products and 2880 two-contact regular pairs; max extension 6")
