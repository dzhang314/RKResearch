#!/usr/bin/env python3
"""Original 2+2: pay an actual regular or marked fourth, then true fifth and opposite fourth."""
from itertools import combinations
from functools import lru_cache
from math import isqrt, lcm
from sys import argv
from flint import nmod_poly,fq_default_poly_ctx,fmpz_mod_poly_ctx,fmpz_poly

assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
D=[1,-27,225,-825,1485,-1287,429]

def cubic_terms(t):
    return (-(t-2)*(t+2)**2,(t-4)*(t+2)*(t-1),-(t-4)**2*(t+2),3*(t-4)**3)

# Certify the reciprocal reduction of the guarded ordered sextic over Z.
r=fmpz_poly([0,1]); h=1+r*r-4*r
old=(-(r-1)**2*(r+1)**4,h*(r+1)**2*(r*r-r+1),-h*h*(r+1)**2,3*h**3)
for j,q in enumerate(cubic_terms(r)):
    assert sum(q[k]*(r*r+1)**k*r**(3-k) for k in range(4))==old[j]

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
    forbidden=(V+2)*(V-2)*(V-4)*(2*V-5)*(3*V-7)
    missing={}
    data={}
    for homes in combinations(grid,3):
        wc=nmod_poly([1],p)
        for x in homes:wc*=V-x
        missing[homes]=tuple(map(int,wc.coeffs()))
        for mark in grid:
            if mark in homes:continue
            q=sum(wc[j]*mark**j*t for j,t in enumerate(cubic_terms(V)))
            assert q.degree()==3 and q.gcd(forbidden).degree()==0
            lc,fs=q.factor()
            assemble=nmod_poly([int(lc)],p)
            for f,m in fs:
                g=MF(list(map(int,f.coeffs())))
                assert g.is_monic() and g.is_irreducible()
                assemble*=f**m
            assert assemble==q and sum(f.degree()*m for f,m in fs)==3
            data[homes,mark]=[(tuple(map(int,f.coeffs())),m) for f,m in fs]
    assert len(missing)==20 and len(data)==60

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
    def profile(d,homes,mark,factor):
        K=field(d);X,O,Z=K([0,1]),K([1]),K([])
        one,zero=O[0],Z[0]
        W=K(list(missing[homes]))
        z=one*mark
        out=[]
        for t,mt in exact_roots(K(list(factor)),X,O,zero):
            s=z*(4-t)
            pi=s*s/(t+2)
            F=pi*(5-2*t)
            assert s!=zero and pi!=zero and F!=zero and s*s-4*pi!=zero
            e0=pi*s/(5*F)
            e1=-6*(s*s-4*pi)/(5*F)
            assert e0!=z
            e=K([e0,e1])
            h2=X*X-s*X+pi
            assert h2(z)!=zero and h2.derivative().gcd(h2).degree()==0
            p3=X*h2
            p4=(X-z)*p3
            ph=I(K,p3);u=I(K,X*p3)
            assert (u-ph*e)%h2==Z and u(z)==ph(z)*e(z)
            assert W.gcd(h2).degree()==0 and ph.gcd(h2).degree()==0
            wr,pr=W%h2,ph%h2
            i=0 if wr[0]!=zero else 1
            assert wr[i]!=zero
            gamma=pr[i]/wr[i]
            T=gamma*W
            assert gamma!=zero and (T-ph)%h2==Z
            assert ph(z)!=zero and T(z)!=zero
            U=ph(z)/T(z)
            assert U!=zero
            R=p4*(I(K,ph)-T*(X-e))+(T-ph)*(I(K,p4)-T*(e-z))
            E,rem=divmod(R,h2*h2)
            assert rem.is_zero() and E.degree()==4
            out.append(((h2,z,ph,T,e,p4),mt,U,E/E[4]))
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
    def fifth(d,info,m,u4,reg,remaining_marks):
        L=field(d); X,O,Z=L([0,1]),L([1]),L([])
        one,zero=O[0],Z[0]
        h2,z,ph,T,e,p4=info
        assert m!=zero and u4!=zero and p4(m)!=zero
        k=(u4-ph(m))/p4(m)
        W4=ph+k*p4
        h4=h2*(X-z)*(X-m)
        p5=X*h4
        assert p5==(X-m)*p4
        Jw,Jp=I(L,W4),I(L,p5)
        v0=X-e+k*(e-z)
        assert (v0*W4-Jw)%h4==Z
        a0,iv,q=W4.xgcd(h4)
        assert a0==O and iv*W4+q*h4==O
        v1=(iv*Jp)%h4
        assert (W4*v1-Jp)%h4==Z and v1.degree()<=3
        if direct:
            # Independent CRT interpolation, no splitting of the first two sites.
            wr=W4%h2
            S,P=-h2[1],h2[0]
            N=wr[0]**2+S*wr[0]*wr[1]+P*wr[1]**2
            assert N!=zero and W4(z)!=zero and W4(m)!=zero
            inv2=(wr[0]+S*wr[1]-wr[1]*X)/N
            base=(inv2*Jp)%h2
            zvalue=(Jp(z)/W4(z)-base(z))/h2(z)
            mvalue=(Jp(m)/W4(m)-base(m))/h2(m)
            v=zvalue+(mvalue-zvalue)/(m-z)*(X-z)
            assert v1==base+h2*v
        Hreg=h2*(X-m) if reg else h2
        R=p5*(Jw-T*v0)+(T-W4)*(Jp-T*v1)
        E,rem=divmod(R,Hreg*Hreg)
        assert rem.is_zero() and E.degree()<=10-2*Hreg.degree()
        opts={}
        for j in remaining_marks:
            assert p5(j)!=zero and T(j)!=zero
            t=X*T(j)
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
    for homes,wc in missing.items():
        rev=tuple(sorted((1-x)%p for x in homes))
        marks=tuple(x for x in grid if x not in homes)
        for a in marks:
            for b in marks:
                yb=(1-b)%p
                for f,mf in data[homes,a]:
                    for g,mg in data[rev,yb]:
                        for mark4 in (False,True):
                            cnt=census[mark4]
                            deg=(2 if mark4 else 12)*lcm(len(f)-1,len(g)-1)
                            cnt["maxdeg"]=max(cnt["maxdeg"],deg)
                            L=field(deg)
                            X,O,Z=L([0,1]),L([1]),L([])
                            one,zero=O[0],Z[0]
                            W=L(list(wc))
                            M={x:(one/c[x])*W(x)**2 for x in marks}
                            assert all(v!=zero for v in M.values())
                            for left,ml,U,el4 in profile(deg,homes,a,f):
                                hleft,zl,pl,Tl,ll,pl4=left
                                if not mark4:
                                    cand=[]
                                    for m,mm in exact_roots(el4,X,O,zero):
                                        assert m!=zero and all(m!=r0 for r0 in grid)
                                        assert pl4(m)!=zero and Tl(m)!=zero
                                        cand.append((None,m,Tl(m),mm,None))
                                else:
                                    cand=[]
                                    for j in marks:
                                        if j==a:continue
                                        m=one*j
                                        q= fourth_mark(deg,left,m)
                                        assert q.degree()==2
                                        for A4,mm in exact_roots(q/q[2],X,O,zero):
                                            assert A4!=zero
                                            cand.append((j,m,Tl(m)*A4,mm,A4))
                                for right,mr,Vamp,er in profile(deg,rev,yb,g):
                                    hright,zr,pr,Tr,lr,pr4=right
                                    rights={j:fourth_mark(deg,right,one*(1-j)) for j in marks if j!=b}
                                    mul=mf*mg*ml*mr
                                    cnt["core"]+=mul
                                    for j4,m,u4,mm,A4 in cand:
                                        leftobs={a:U}
                                        if mark4:leftobs[j4]=A4
                                        count=mul*mm
                                        same=b in leftobs
                                        cnt["same" if same else "diff"]+=count
                                        B=hleft*hright.compose(1-X)
                                        if not mark4:B*=X-m
                                        assert B.degree()==(4 if mark4 else 5) and B[B.degree()]==one
                                        assert all(B(j)!=zero for j in homes+marks)
                                        Q=Z
                                        for n,x in enumerate(homes):
                                            num=O;den=1
                                            for k,y in enumerate(homes):
                                                if n!=k:num*=X-y;den=den*(x-y)%p
                                            Q+=num*(c[x]*inv(den)/B(x))
                                        assert Q.degree()<=2 and all(Q(x)*B(x)==one*c[x] for x in homes)
                                        A={j:B(j)*Q(j)/c[j] for j in marks}
                                        F={j:B(j)*W(j)/c[j] for j in marks}
                                        assert all(F[j]!=zero for j in marks)
                                        H=M[b]*Vamp*leftobs[b]*O if same else X
                                        def line(j,u):
                                            assert u!=zero
                                            return (((1-A[j])*u-1)*H-M[j]*u*(u-1))/(F[j]*u)
                                        obs={**leftobs,b:Vamp}
                                        dS=2 if mark4 else 1
                                        S=[Z]*3
                                        # Interpolate each line in the known label values; any
                                        # remaining scalar is the actual monic hull freedom.
                                        for j,u in obs.items():
                                            num=O;den=one
                                            for k in obs:
                                                if j!=k:num*=X-k;den*=j-k
                                            assert den!=zero
                                            val=line(j,u)/den
                                            for h in range(len(obs)):S[h]+=num[h]*val
                                        if same:
                                            hb=O
                                            for j in obs:hb*=X-j
                                            assert hb.degree()==dS
                                            for k0 in range(dS+1):S[k0]+=hb[k0]*X
                                        assert all(S[i].degree()<=1 for i in range(3))
                                        def at(j):return S[0]+j*S[1]+j*j*S[2]
                                        assert all(at(j)==line(j,u) for j,u in leftobs.items()) and at(b)==line(b,Vamp)
                                        h0=H[0]*Q+(S[0][0]+S[1][0]*X+S[2][0]*X*X)*W
                                        h1=H[1]*Q+(S[0][1]+S[1][1]*X+S[2][1]*X*X)*W
                                        assert all(h0(x)*B(x)==H[0]*c[x] and h1(x)*B(x)==H[1]*c[x] for x in homes)
                                        pure,el,ls=fifth(deg,left,m,u4,not mark4,tuple(j for j in marks if j not in leftobs))
                                        assert pure!=zero
                                        cnt["pure"]+=3*count
                                        dl,dr=6 if mark4 else 4,4
                                        ni=5 if mark4 else 4
                                        if el.degree()<dl:cnt["ldrop"]+=count
                                        if er.degree()<dr:cnt["rdrop"]+=count
                                        leftg=[("regular",None,dl,norm_clock(L,el,h0,h1,dl,ni))]
                                        rightg=[("regular",None,dr,norm_clock(L,er,h0.compose(1-X),h1.compose(1-X),dr,ni))]
                                        def mark_gate(j,f,op):
                                            if j in op:
                                                Y=H/(M[j]*op[j])
                                                P=f[0]+f[1]*Y+f[2]*Y*Y
                                                assert P.degree()<=2
                                                if direct:assert P==f.compose(Y)
                                                return ("mate",j,2,P)
                                            ss=1+((1-A[j])*H-F[j]*at(j))/M[j];pp=H/M[j]
                                            return ("other",j,2,other_gate(L,f,ss,pp))
                                        leftg += [mark_gate(j,f,{b:Vamp}) for j,f in ls.items()]
                                        rightg += [mark_gate(j,f,leftobs) for j,f in rights.items()]
                                        assert len(leftg)==(2 if mark4 else 3) and len(rightg)==3
                                        cnt["placements"]+=len(leftg)*len(rightg)*count
                                        for kl,jl,dl,fl in leftg:
                                            for kr,jr,dr,fr in rightg:
                                                assert fl.degree()<=dl and fr.degree()<=dr
                                                assert fl.degree()==dl or fr.degree()==dr
                                                if fl.degree()<dl or fr.degree()<dr:
                                                    cnt["single_drop"]+=count
                                                    assert mark4 and same and kr=="mate" and fr.degree()==0 and fl.degree()==dl
                                                common=fl.gcd(fr)
                                                assert common.degree()==0
                                                if direct:assert (eu_res(fl,fr,zero,one)!=zero)==(common.degree()==0)
    keys=("core","same","diff","pure","placements","single_drop")
    assert tuple(census[False][k] for k in keys)==(1620,2160,4320,19440,58320,0)
    assert tuple(census[True][k] for k in keys)==(1620,4320,2160,19440,38880,8640)
    for mark,counts in census.items():
        print(p,"marked-fourth" if mark else "regular-fourth",
              "1620 symmetric paired cores; shared / distinct",counts["same"],counts["diff"],
              "19440 pure guards; weighted pairs",counts["placements"],
              "clock drops",counts["ldrop"],counts["rdrop"],
              "constant mate drops with full paired lead",counts["single_drop"],"max extension",counts["maxdeg"])
