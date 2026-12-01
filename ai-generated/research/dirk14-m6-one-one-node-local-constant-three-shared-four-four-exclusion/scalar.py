#!/usr/bin/env python3
"""Two-orientation arithmetic, with all relative residue embeddings retained."""
from itertools import combinations, permutations
from functools import lru_cache
from math import isqrt, lcm
from sys import argv
from flint import nmod_poly,nmod_mpoly_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx

assert len(argv)==2 and argv[1] in ("fast","direct")
direct=argv[1]=="direct"
D=[1,-27,225,-825,1485,-1287,429]
for p in (1237,202751,202987):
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
            ph=J(p3);U=J(X*p3);P=J(ph)
            assert ph(a)!=zero and ph(b)!=zero
            e1=(U(b)/ph(b)-U(a)/ph(a))/(b-a)
            e0=U(a)/ph(a)-a*e1
            assert e0!=z
            e=K([e0,e1])
            T=w*(ph(a)/w(a))
            E=p4*(P-T*(X-e))+(T-ph)*(J(p4)-T*(e-z))
            h3=(X-a)*(X-b)*(X-z)
            assert E.degree()==8
            base,rem=divmod(E,h3*h3)
            assert rem.is_zero() and base.degree()==2
            base*=one/base[2]
            assert base[2]==one
            output.append((h3,base,m))
        return output

    count=0;maxdeg=0
    for homes,(w,fs) in data.items():
        rev=tuple(sorted((1-x)%p for x in homes))
        _,gs=data[rev]
        for f,nf in fs:
            for g,ng in gs:
                d=lcm(len(f)-1,len(g)-1)
                maxdeg=max(maxdeg,d)
                K=field(d)
                X,O=K([0,1]),K([1])
                one,zero=O[0],K([])[0]
                R=[X-(1-x) for x in homes]
                for hleft,aleft,ms in profiles(d,homes,f):
                    for hright,aright,mt in profiles(d,rev,g):
                        ell,eta=aleft[1],aleft[0]
                        muls=[hleft(x)*hright(1-x) for x in homes]
                        assert all(v!=zero for v in muls)
                        A,B=K([]),K([])
                        for i in range(3):
                            j,k=(i+1)%3,(i+2)%3
                            a,b=homes[j],homes[k]
                            base=(b-a)*c[homes[i]]*muls[j]*muls[k]*R[j]*R[k]
                            A+=base*(a*b-eta)
                            B+=base*(-a-b-ell)
                        N=A*A-ell*A*B+eta*B*B
                        assert N.gcd(aright).degree()==0
                        if direct:
                            # Independent 4x4 multiplication determinant:
                            # reduce Xi modulo both monic quadratics.
                            a=A%aright;b=B%aright;al,be=aright[1],aright[0]
                            U=[a[0],b[0],a[1],b[1]]
                            def mx(t):
                                d,e,f,g=t
                                return [-eta*e,d-ell*e,-eta*g,f-ell*g]
                            def my(t):
                                d,e,f,g=t
                                return [-be*f,-be*g,d-al*f,e-al*g]
                            cols=[U,mx(U),my(U),mx(my(U))]
                            mat=[[cols[j][i] for j in range(4)] for i in range(4)]
                            dt=zero
                            for pi in permutations(range(4)):
                                term=one
                                for i,j in enumerate(pi):term*=mat[i][j]
                                bit=sum(pi[i]>pi[j] for i in range(4) for j in range(i+1,4))%2
                                dt+=term if bit==0 else -term
                            rem=N%aright
                            assert dt==rem[0]**2-al*rem[0]*rem[1]+be*rem[1]**2 and dt!=zero
                        count+=nf*ng*ms*mt
    assert count==2000 and maxdeg==40
    print(p,"20 fixed triples, 2000 complete opposite pairs, max composition degree 40; every determinant excluded")
