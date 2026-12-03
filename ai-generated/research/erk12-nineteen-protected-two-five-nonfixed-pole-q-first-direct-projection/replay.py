#!/usr/bin/env python3
"""Direct characteristic-zero projection and actual fixed linear fibres."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

import flint
import sympy as s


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
fp,f1,f2,R3=finite.fp,finite.f1,finite.f2,finite.R3


def un(F,index=0):
    cs=[0]*(F.degrees()[index]+1)
    for mon,c in F.to_dict().items():
        assert all(v==0 for j,v in enumerate(mon) if j!=index)
        cs[mon[index]]=int(c)
    return flint.fmpz_poly(cs)


def digest(F):
    return sha256(",".join(map(str,F.coeffs())).encode()).hexdigest()


def direct():
    U=fp(f2).resultant(R3,"r")
    assert U.degrees()==(206,0,140,0)
    uc,uf=U.factor()
    big,bexp=next((f,m) for f,m in uf if f.degrees()[2]==110)
    lead,lexp=next((f,m) for f,m in uf if f.degrees()[2]==5)
    assert big.degrees()==(149,0,110,0) and bexp==1
    assert lead.degrees()==(2,0,5,0) and lexp==6
    lc=fp(s.Poly(f2,r).LC())
    assert lc==2*lead or lc==-2*lead
    Ufac=fp(z**12*(z-2)**9*(z-3)**6*(3*z-5)**6*(9*z*z-46*z+60)**6)
    assert U==uc*Ufac*lead**6*big
    assert s.discriminant(9*z*z-46*z+60,z)==-44
    lp=un(fp(f1).resultant(lead,"t"))
    assert lp.degree()==25
    _,lf=lp.factor()
    assert len(lf)==1 and lf[0][0].degree()==25 and lf[0][1]==1
    mp=un(fp(f1).resultant(big,"t"))
    assert mp.degree()==1050
    _,mf=mp.factor()
    small={(0,1):91,(-2,1):30,(20,-15,3):16,(40,-50,11):5}
    assert {tuple(map(int,f.coeffs())):m for f,m in mf if f.degree()<=2}==small
    facts={f.degree():f for f,m in mf if f.degree()>2}
    assert sorted(facts)==[133,155,599] and all(m==1 for f,m in mf if f.degree()>2)
    assert digest(facts[155])=="04665eb6b9a294ae96afad056ee4cc2409489c5f6f38abf45a4617cf2051682e"
    facts[2]=flint.fmpz_poly([40,-50,11])
    facts[25]=lf[0][0]
    return big,lead,facts


def fixed():
    ctx=flint.fmpz_mpoly_ctx.get(("r","t"),"lex")

    def spec(F,zz):
        a,b=int(s.numer(zz)),int(s.denom(zz))
        deg=F.degrees()[0]
        cs={}
        for (j,k,l,m),c in F.to_dict().items():
            assert not m
            cs[(k,l)]=cs.get((k,l),0)+int(c)*a**j*b**(deg-j)
        return ctx.from_dict(cs)

    for zz,rm,m,degs,proj in [
        (s.S(3),(4,1),6,(12,10),110),
        (s.Rational(5,3),(0,1),3,(15,10),125),
    ]:
        aa,bb,cc=[spec(f,zz) for f in (fp(f1),fp(f2),R3)]
        rr0,tt0=ctx.gens()
        q,rem=divmod(cc,(rr0-rm[0])**m)
        assert rem.is_zero() and q.degrees()==degs
        res=bb.resultant(q,"r")
        assert res.degrees()==(0,proj)
        ds=un(aa,1).gcd(un(res,1))
        assert ds.degree()==0
        print("fixed z",zz,"projection degree",proj,"gcd degree",ds.degree())


if __name__=="__main__":
    bm,lm,facts=direct()
    for deg,g in sorted(facts.items()):
        print("factor degree",deg,"ascending coefficient sha256",digest(g))
    fixed()
