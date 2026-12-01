#!/usr/bin/env python3
"""Original 2+1: genuine RAA against the true regular fourth."""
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
    def raa(d,homes,first,second):
        L=field(d); X,O,Z=L([0,1]),L([1]),L([])
        one,zero=O[0],Z[0]
        W=L(list(missing[homes]))
        b,z=one*first,one*second
        out=[]
        for a,ma in exact_roots(L(list(pair[first,second])),X,O,zero):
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
    cnt=Counter()
    for homes,wc in missing.items():
        rev=tuple(sorted((1-x)%p for x in homes))
        marks=tuple(x for x in grid if x not in homes)
        for a in marks:
            for b in marks:
                for z in marks:
                    if z==b:continue
                    yb,yz=(1-b)%p,(1-z)%p
                    newright=next(j for j in marks if j not in (b,z))
                    for f,mf in data[homes,a]:
                        d=12*lcm(len(f)-1,2)
                        L=field(d);X,O,Z=L([0,1]),L([1]),L([])
                        one,zero=O[0],Z[0]
                        cnt["maxdeg"]=max(cnt["maxdeg"],d)
                        W=L(list(wc))
                        M={k:W(k)**2/c[k] for k in marks}
                        assert all(v!=zero for v in M.values())
                        for left,ml,U,el4 in profile(d,homes,a,f):
                            hleft,zl,pl,Tl,ll,pl4=left
                            for mr,Vb,Vz,right,er in raa(d,rev,yb,yz):
                                hright=right[0]
                                Vobs={b:Vb,z:Vz}
                                Rmark=fourth_mark(d,right,one*(1-newright))
                                mul=mf*ml*mr
                                cnt["rbr"]+=mul
                                for m,mm in exact_roots(el4,X,O,zero):
                                    assert m!=zero and all(m!=k for k in grid)
                                    assert pl4(m)!=zero and Tl(m)!=zero
                                    count=mul*mm
                                    same=a in Vobs
                                    cnt["same" if same else "diff"]+=count
                                    B=-hleft*(X-m)*hright.compose(1-X)
                                    assert B.degree()==4 and B[4]==one
                                    assert all(B(k)!=zero for k in homes+marks)
                                    Q=Z
                                    for n,k in enumerate(homes):
                                        num=O;den=1
                                        for i,l in enumerate(homes):
                                            if i!=n:num*=X-l;den=den*(k-l)%p
                                        Q+=num*(c[k]*inv(den)/B(k))
                                    assert Q.degree()<=2 and all(Q(k)*B(k)==one*c[k] for k in homes)
                                    A={k:B(k)*Q(k)/c[k] for k in marks}
                                    F={k:B(k)*W(k)/c[k] for k in marks}
                                    assert all(v!=zero for v in F.values())
                                    H=M[a]*U*Vobs[a]*O if same else X
                                    def line(k,u):
                                        assert u!=zero
                                        return (((1-A[k])*u-1)*H-M[k]*u*(u-1))/(F[k]*u)
                                    S=[Z]*3
                                    obs={a:U,**Vobs}
                                    for k,u in obs.items():
                                        num=O;den=one
                                        for l in obs:
                                            if l!=k:num*=X-l;den*=k-l
                                        assert den!=zero
                                        v=line(k,u)/den
                                        for i in range(len(obs)):S[i]+=num[i]*v
                                    if same:
                                        q=(X-b)*(X-z)
                                        for i in range(3):S[i]+=q[i]*X
                                    def at(k):return S[0]+k*S[1]+k*k*S[2]
                                    assert at(a)==line(a,U)
                                    assert all(at(k)==line(k,v) for k,v in Vobs.items())
                                    assert all(t.degree()<=1 for t in (H,*S))
                                    h0=H[0]*Q+W*(S[0][0]+S[1][0]*X+S[2][0]*X**2)
                                    h1=H[1]*Q+W*(S[0][1]+S[1][1]*X+S[2][1]*X**2)
                                    assert all(h0(k)*B(k)==H[0]*c[k] and h1(k)*B(k)==H[1]*c[k] for k in homes)
                                    pure,el,ls=fifth(d,left,m,Tl(m),True,tuple(j for j in marks if j!=a))
                                    assert pure!=zero
                                    cnt["pure"]+=3*count
                                    leftg=[("regular",4,norm_clock(L,el,h0,h1,4,5))]
                                    rightg=[("regular",6,norm_clock(L,er,h0.compose(1-X),h1.compose(1-X),6,5))]
                                    def mark_gate(j,f,op):
                                        if j in op:
                                            Y=H/(M[j]*op[j])
                                            P=f[0]+f[1]*Y+f[2]*Y*Y
                                            assert P.degree()<=2
                                            if direct:assert P==f.compose(Y)
                                            return ("mate",2,P)
                                        ss=1+((1-A[j])*H-F[j]*at(j))/M[j];pp=H/M[j]
                                        return ("other",2,other_gate(L,f,ss,pp))
                                    leftg += [mark_gate(j,f,Vobs) for j,f in ls.items()]
                                    rightg += [mark_gate(newright,Rmark,{a:U})]
                                    assert len(leftg)==3 and len(rightg)==2
                                    cnt["placements"]+=6*count
                                    for kl,dl,fl in leftg:
                                        for kr,dr,fr in rightg:
                                            assert fl.degree()<=dl and fr.degree()<=dr
                                            assert fl.degree()==dl or fr.degree()==dr
                                            if fl.degree()<dl or fr.degree()<dr:
                                                cnt["const"]+=count
                                                assert same and kl=="mate" and fl.degree()==0 and fr.degree()==dr
                                            assert fl.gcd(fr).degree()==0
                                            if direct:assert eu_res(fl,fr,zero,one)!=zero
    keys=("rbr","same","diff","pure","placements","const","maxdeg")
    assert tuple(cnt[k] for k in keys)==(2160,5760,2880,25920,51840,11520,72)
    print(p,"2160 early cores; 5760 shared / 2880 distinct fourth roots;"
          " 25920 pure guards; 51840 weighted pairs with 11520 constant mates and full partner leading;"
          " max extension 72")
