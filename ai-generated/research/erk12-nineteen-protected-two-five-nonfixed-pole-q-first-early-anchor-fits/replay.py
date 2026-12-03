#!/usr/bin/env python3
"""Four original q-first scalar anchors: exact factorization and residue gcds."""
from pathlib import Path
import sys
import sympy as s
import flint

sys.path.insert(0,str(Path(__file__).resolve().parent.parent /
                     "erk12-nineteen-protected-two-five-nonfixed-pole-q-first-regular-finite"))
from replay import z,r,t,x,La,P,M20,f1,f2,a2,Zq


def pz(f):
    return flint.fmpz_poly(list(map(int,reversed(s.Poly(f,z).all_coeffs()))))


mt=[pz(s.Poly(M20,r).nth(k)) for k in range(21)]
terms=[s.Poly(g,z,r,t,x).terms() for g in (f1,f2,a2,Zq)]


def residue(G,rn,prime):
    ff=flint.nmod_poly(list(map(int,G.coeffs())),prime)
    assert ff.degree()==G.degree()
    _,fac=ff.factor()
    assert all(m==1 for _,m in fac)
    assert sum(g.degree() for g,m in fac)==G.degree()
    en,ed=map(pz,s.fraction(rn))
    out=[]
    for g,_ in fac:
        K=flint.fq_default_ctx(
            modulus=flint.fmpz_mod_poly_ctx(prime)(list(map(int,g.coeffs()))),
            var="Z",fq_type="FQ_NMOD",check_modulus=False,
        )
        C=flint.fq_default_poly_ctx(K)
        Z=K.gen()
        cv=lambda a:K(int(a)%prime)
        dn,nn=K(list(map(int,ed.coeffs()))),K(list(map(int,en.coeffs())))
        assert not dn.is_zero()
        R=nn/dn
        assert not (Z*(Z-1)*(Z-2)*R*(R-1)*(R-2)*(R-Z)).is_zero()
        assert not (3*Z*Z-15*Z+20).is_zero()

        def pick(terms,index,T):
            coeff=[K.zero()]*(max(m[index] for m,c in terms)+1)
            for m,c in terms:
                v=cv(c)*Z**m[0]*R**m[1]
                if index==3: v*=T**m[2]
                coeff[m[index]]+=v
            return C(coeff)

        u,v=[pick(h,2,K.zero()) for h in terms[:2]]
        assert (u.degree(),v.degree())==(5,5)
        q=u.gcd(v)
        assert q.degree()==1
        T=-q[0]/q[1]
        A,Zp=[pick(h,3,T) for h in terms[2:]]
        assert (A.degree(),Zp.degree())==(2,3)
        assert A.gcd(Zp).degree()==0
        out.append(g.degree())
    return sorted(out)


def run():
    specs=[
        (0,-z*(z-2)*(3*z-5)/P,85,{(0,1):10,(-2,1):10,(-5,3):5},
          {60:(17,[2,4,4,5,11,34])}),
        (1,-(z-2)*(3*z*z-10*z+10)/P,85,
          {(0,1):5,(-2,1):10,(15,-13,3):5},
          {60:(29,[2,4,17,37])}),
        (2,2-z,45,{(-2,1):10},
          {3:(17,[3]),32:(17,[1,2,9,20])}),
        (z,z*(z-2)*(2*z-5)/P,85,{(0,1):10,(-2,1):10},
          {65:(31,[4,10,51])}),
    ]
    assert s.discriminant(3*z*z-13*z+15,z)==-11
    for anchor,form,deg,small,good in specs:
        rn=s.factor(-La(anchor))
        assert s.cancel(rn-form)==0
        en,ed=map(pz,s.fraction(rn))
        rr=sum((m*en**k*ed**(20-k) for k,m in enumerate(mt)),flint.fmpz_poly([0]))
        assert rr.degree()==deg
        _,ff=rr.factor()
        assert {tuple(map(int,g.coeffs())):m for g,m in ff if g.degree()<=2}==small
        assert sorted(g.degree() for g,m in ff if g.degree()>2)==sorted(good)
        for g,m in ff:
            if g.degree()<=2: continue
            assert m==1
            prime,dd=good[g.degree()]
            out=residue(g,rn,prime)
            assert out==dd
            print("anchor",anchor,"factor degree",g.degree(),"prime",prime,"residue degrees",out)


if __name__=="__main__":
    run()
