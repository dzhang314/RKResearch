#!/usr/bin/env python3
"""Exact original leading-loss tests, degree two and degree twenty-five."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import sympy as s
import flint


def load_finite():
    p=Path(__file__).resolve().parent.parent/(
        "erk12-nineteen-protected-two-five-nonfixed-pole-q-first-regular-finite/replay.py"
    )
    spec=spec_from_file_location("erk12_qfirst_finite",p)
    assert spec is not None and spec.loader is not None
    m=module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


finite=load_finite()
z,r,t,x=finite.z,finite.r,finite.t,finite.x
fp,R3,f1,f2=finite.fp,finite.R3,finite.f1,finite.f2
F1,F2=fp(f1),fp(f2)
L=s.Poly(f2,r).LC()
Lf=fp(L)
Q2=11*z*z-50*z+40


def q2():
    assert s.rem(s.Poly(f1,t).LC(),Q2,z)==0
    assert s.degree(s.rem(s.Poly(f1,t).nth(4),Q2,z),z)>=0
    for prime,expected in [(17,[6,14]),(41,[22,31])]:
        zz=flint.nmod_poly([40,-50,11],prime)
        assert zz.degree()==2
        _,roots=zz.factor()
        assert len(roots)==2 and all(g.degree()==m==1 for g,m in roots)
        ctx=flint.nmod_mpoly_ctx.get(("r","t"),prime,"lex")

        def spec(F,Z):
            d={}
            for (a,b,c,xp),u in F.to_dict().items():
                assert not xp
                d[(b,c)]=(d.get((b,c),0)+int(u)*pow(Z,a,prime))%prime
            return ctx.from_dict(d)

        def tp(F):
            cs=[0]*(F.degrees()[1]+1)
            for (b,c),u in F.to_dict().items():
                assert not b
                cs[c]=int(u)
            return flint.nmod_poly(cs,prime)

        out=[]
        for f,_ in roots:
            Z=(-int(f[0])*pow(int(f[1]),-1,prime))%prime
            a,b,c=[spec(F,Z) for F in (F1,F2,R3)]
            assert a.degrees()==(0,4)
            assert (b.degrees()[0],c.degrees()[0])==(5,18)
            assert tp(a).gcd(tp(b.resultant(c,"r"))).degree()==0
            out.append(Z)
        assert sorted(out)==expected
        print("quadratic branch",prime,expected)


def g25():
    G=s.Poly(s.resultant(f1,L,t),z).primitive()[1]
    assert G.degree()==25
    Gs=list(map(int,reversed(G.all_coeffs())))
    if Gs[-1]<0:Gs=[-a for a in Gs]
    assert sha256(",".join(map(str,Gs)).encode()).hexdigest()==\
        "bf9e541191f2a5a9706a6927e70b210cd49eeaebcf9365dc465fedd1ba6dee0a"
    terms=[u.to_dict() for u in (F1,Lf,F2,R3)]
    for prime,expected in [(31,[2,3,4,16]),(37,[1,1,1,22])]:
        zz=flint.nmod_poly(Gs,prime)
        assert zz.degree()==25
        _,factors=zz.factor()
        assert all(m==1 for _,m in factors)
        assert sum(f.degree() for f,m in factors)==25
        sizes=[]
        for f,_ in factors:
            K=flint.fq_default_ctx(
                modulus=flint.fmpz_mod_poly_ctx(prime)(list(map(int,f.coeffs()))),
                var="Z",fq_type="FQ_NMOD",check_modulus=False,
            )
            C=flint.fq_default_poly_ctx(K)
            Z=K.gen()
            cv=lambda n:K(int(n)%prime)

            def reduce_terms(data,j,T):
                out=[K.zero()]*(max(m[j] for m in data)+1)
                for m,a in data.items():
                    assert m[3]==0
                    v=cv(a)*Z**m[0]
                    if j!=2:v*=T**m[2]
                    out[m[j]]+=v
                return C(out)

            u,v=[reduce_terms(g,2,K.zero()) for g in terms[:2]]
            assert u.degree()==v.degree()==5
            h=u.gcd(v)
            assert h.degree()==1
            T=-h[0]/h[1]
            u,v=[reduce_terms(g,1,T) for g in terms[2:]]
            # F2's r^5 coefficient vanishes exactly on the selected characteristic-zero branch.
            # Check the lower leader; the R3 drop does not need a refund.
            assert u.degree()==4 and v.degree()==16
            assert u.gcd(v).degree()==0
            sizes.append(f.degree())
        assert sorted(sizes)==expected
        print("degree-25 leading branch",prime,expected)


if __name__=="__main__":
    q2()
    g25()
