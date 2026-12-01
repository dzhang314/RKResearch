#!/usr/bin/env python3
"""Original 1+0 RAA × AAR: double-shared actual product equality."""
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

    cnt=0
    K=field(2);X,O,Z=K([0,1]),K([1]),K([])
    one,zero=O[0],Z[0]
    for homes,wc in missing.items():
        rev=tuple(sorted((1-x)%p for x in homes))
        marks=tuple(x for x in grid if x not in homes)
        W=K(list(wc))
        for a in marks:
            for j in marks:
                if a==j:continue
                for b,z in ((a,j),(j,a)):
                    yb,yz=(1-b)%p,(1-z)%p
                    for ml,Ua,Uj,left,fl in raa(2,homes,a,j):
                        for mr,Vb,Vz,right,fr in rational_right(2,rev,yb,yz):
                            obs={b:Vb,z:Vz}
                            A=W(a)**2*Ua*obs[a]
                            J=W(j)**2*Uj*obs[j]
                            assert A!=zero and J!=zero
                            v=A/c[a]-J/c[j]
                            assert v!=zero
                            if direct:assert v*c[a]*c[j]==c[j]*A-c[a]*J and c[j]*A-c[a]*J!=zero
                            cnt+=ml*mr
    assert cnt==480
    print(p,"480 double-shared actual RAA/AAR pairs violate equality of the two products; degree 2")
