#!/usr/bin/env python3
"""Original 2+1 RAA × marked fourth with two globally shared observed marks."""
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

    count,maxdeg=0,0
    for homes,wc in missing.items():
        rev=tuple(sorted((1-x)%p for x in homes))
        marks=tuple(x for x in grid if x not in homes)
        for a in marks:
            for j in marks:
                if j==a:continue
                for b,z in ((a,j),(j,a)):
                    yb,yz=(1-b)%p,(1-z)%p
                    for f,mf in data[homes,a]:
                        d=lcm(len(f)-1,2)
                        L=field(d);X,O,Z=L([0,1]),L([1]),L([])
                        one,zero=O[0],Z[0]
                        maxdeg=max(maxdeg,d)
                        W=L(list(wc))
                        M={k:W(k)**2/c[k] for k in (a,j)}
                        assert all(v!=zero for v in M.values())
                        for left,ml,U,efile in profile(d,homes,a,f):
                            q=fourth_mark(d,left,one*j)
                            assert q.degree()<=2
                            for mr,Vb,Vz,right,co in raa(d,rev,yb,yz):
                                Vobs={b:Vb,z:Vz}
                                top=M[a]*U*Vobs[a]
                                bot=M[j]*Vobs[j]
                                assert top!=zero and bot!=zero
                                u4=top/bot
                                value=q(u4)
                                assert value!=zero
                                if direct:
                                    # Clear both powers of the sole denominator
                                    # independently from evaluating the polynomial.
                                    pp=q[0]*bot**2+q[1]*top*bot+q[2]*top**2
                                    assert pp==value*bot**2 and pp!=zero
                                count+=mf*ml*mr
    assert count==1440 and maxdeg==6
    print(p,"1440 double-shared products, both physical orderings, incompatible with the actual marked fourth; max extension 6")
