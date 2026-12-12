#!/usr/bin/env python3
"""One finite f11 pair orbit: the actual cleared and ordinary fifth companion."""

import json
import runpy
from hashlib import sha256
from math import prod
from os import environ, pathsep
from pathlib import Path
from sys import argv

BASE="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-"
PREFIX="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-"
PAIR=PREFIX+"repeated-good-f11-pairs"
PILOT=BASE+"cubic-residue-p19-pilot"
TWO=BASE+"two-cubic-resultant-p19-preflight"
PINS={
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-cubic-residue-p19-pilot": "0822a5d028edab2b61b6c90a6b020fc99cdfd4dd5d2d7e497113aee9748aee3d",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f11-pairs": "c3cddd2e00257141dd641aa0cc437ddd518a2a92e6731fd272290ec6dce0fcfe",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f11-type-preflight": "fb8dc722593ecfe3a63b2968713b28bc1432d45b508a7cc04da4e6c9615e14e8",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-two-cubic-resultant-p19-preflight": "b680a708842d4b69bc318cc3ee53c4a0b324ded71c5328eb453ec55418376beb",
}
PAIR_OUT="b3861b6f5817b5e553ab7e46cbd03b8138fb4093d86eb0fe9f7b47b3b728e03c"
PAIR_SOURCE="8c01e22ab110e60b349c74132e7c0fa4d00e9c76cd66932f84af9ead09a00982"
PILOT_SOURCE="fa3d1f8d4392cb5a383f03fb3fe25931118da55aac2e2ed2e19989e57efcb6d1"
TWO_SOURCE="d7e02d696b8a17eb26338cc27cffc865956f9cf0615e15de053a0ed97ca61bc0"
RECORDS="64414aa7e73fbc739e1f755fdf19bfc52849488d866936e06a1e10ab6a42a012"
COVERAGE="9719feaa1b0a3eb7bd84f6ba3ba88c8083d5874ded7c288f7eed3f48fbc6443c"
MODULUS="8fb79c18fd9b7da05e5df79d356fcb1ffef5b15db9bf3415a80cb0b76878459c"
FIRST=(1,4,5,6)
ORBIT=[(1,4,5,6),(1,5,4,6),(1,6,4,5)]
OMITTED=[0,2,3]
DEG=66
Q=19**11


def require(check,where,value=None):
    if not check:
        raise ValueError((where,value))


def sha(x):
    return sha256(x).hexdigest()


def folders():
    here=Path(__file__).resolve().parent
    text=(here/"PINNED.tsv").read_text().splitlines()
    require(text[0]=="packet\tmanifest_sha256" and len(text)==len(PINS)+1,"pin header")
    require(dict(line.split("\t") for line in text[1:])==PINS,"pin rows")
    roots=tuple(Path(path).resolve() for path in
                environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
    return {name:next(root/name for root in roots if (root/name/"SHA256SUMS").is_file() and
                      sha((root/name/"SHA256SUMS").read_bytes())==digest)
            for name,digest in PINS.items()}


def ordinary_omegas(R,early,r,direct):
    require(not direct,"ordinary determinant construction mode")
    E=R.base_field()
    pairs=[]
    for i,s in enumerate(early):
        a,b=(w for j,w in enumerate(early) if i!=j)
        rp=r*(r-a)*(r-b)
        er=2*(r-a)*(r-b)+2*r*((r-a)+(r-b))
        tp=(s-a)*(s-b)
        td=2*((s-a)+(s-b))
        L=(3*s-2*r)*tp-s*(r-s)*td
        B=2*tp+s*td
        den=s**3*tp**3
        require(den!=E(0),"ordinary Hermite clock denominator",i)
        pairs.append((rp*rp*L/den,rp*(rp*B-er*L)/den))
    return pairs


def direct_ordinary(R,W,early,r,vpoly,omitted,primitive):
    # Form the polynomial in the integration variable separately at each
    # permitted fifth node e, then integrate before combining scalar probes.
    E=R.base_field()
    X=R.gen()
    div=X*(X-r)*prod((X-s for s in early),start=R.one())
    require(len(omitted)==3 and
            W==prod((X-s for s in (r,*early,*omitted)),start=R.one()),
            "paid complementary nodes")
    weights=[R(list(a)) for a in ordinary_omegas(R,early,r,False)]
    factors=[]
    for e in omitted:
        dv=div(e)
        require(dv!=E(0),"omitted-node clock divisor")
        source=div*(X-e)
        Ue,T=[],[]
        for j in (0,1):
            J=primitive(R,X**j*source)
            vr=vpoly(r)
            Ir=J(r)
            Ue.append(vr*J(e)-vpoly(e)*Ir)
            v=R.zero()
            for i,s in enumerate(early):
                Us=vr*J(s)-vpoly(s)*Ir
                exterior=prod((e-w for k,w in enumerate(early) if k!=i),start=E(1))
                v+=weights[i]*(Us*exterior)
            T.append(v)
        factors.append((T[1]*Ue[0]-T[0]*Ue[1])*dv.inverse())
    return prod(factors,start=R.one()),factors


def main():
    require(len(argv)==1,"no extra branch arguments")
    fs=folders()
    ps=fs[PAIR]/"pairs.py"
    require(sha(ps.read_bytes())==PAIR_SOURCE,"pinned pair code")
    # All are named read-only helper calls; the Gate-A/B main is never entered.
    pair=runpy.run_path(str(ps),run_name="f11_pair_math")
    lines=pair["manifest_receipt"](fs[PAIR],PINS[PAIR],PAIR_OUT)
    cert=pair["only"](lines,"pair certification ")
    require(cert["representatives"]==88 and cert["roles"]==420 and
            cert["coverage_sha256"]==COVERAGE and cert["survivor_records_sha256"]==RECORDS and
            cert["vanishing_individual_roles"]==3 and cert["corank_cost"]==6,"pair coverage")
    sv=[json.loads(s[14:]) for s in lines if s.startswith("pair survivor ")]
    require(len(sv)==1 and pair["hs"](sv)==RECORDS,"sole survivor orbit")
    source=sv[0]
    require(tuple(source["representative"])==FIRST and
            [tuple(w) for w in source["orbit"]]==ORBIT and source["length"]==3 and
            source["rank"]==4 and not source["all_projective"] and not source["infinity"] and
            source["infinity_multiplicity"]==0,"finite rank-four representative")
    carry=pair["carry"]()
    require(pair["only"](lines,"retained support ")==carry,"exact unchanged complements")
    data=pair["checked_inputs"]()
    model=pair["only"](lines,"field ")
    require(model["modulus_sha256"]==MODULUS,"exact field modulus")
    E,R,t,clocks=pair["load_model"](data,model)
    W=pair["cert_model"](data,E,R,t,clocks)
    rank,det,replayed,M,F=pair["pair"](data,E,R,clocks,FIRST,tuple(ORBIT))
    require(rank==4 and det==E(0) and replayed==source,"exact representative M,F,guard records")
    Z=E.gen()
    guard=pair["field_poly"](source["guard"],Z,E,R,DEG)
    g=M.gcd(F)
    require(g.degree()==2 and g.is_monic() and g.gcd(g.derivative()).is_one() and
            g.gcd(guard).is_one() and g==pair["field_poly"](source["finite_guard_unit"],Z,E,R,DEG),
            "square-free finite guard-unit support")
    require(not (pair["coef"](M,3,E)==E(0) and pair["coef"](F,3,E)==E(0)),"no infinity")
    # Verify the entire relative role transport as indices, without more M/F/K calls.
    perm=model["frobenius"]
    def next_role(q):
        i,j,k,l=(perm[i] for i in q)
        return (i,j,*sorted((k,l)))
    require([next_role(a) for a in ORBIT]==ORBIT[1:]+ORBIT[:1],"relative role orbit")
    require(perm[1]==1 and {perm[i] for i in (4,5,6)}=={4,5,6} and
            sorted(set(range(7))-set(FIRST))==OMITTED and
            {perm[i] for i in OMITTED}==set(OMITTED),
            "symmetric chart and omitted roles under Frob")
    r,u,a,b=(clocks[i] for i in FIRST)
    early=(a,b,u)
    omitted=tuple(clocks[i] for i in OMITTED)

    read=pair["loads_funcs"]
    n=read(fs[TWO],"preflight.py",TWO_SOURCE,("integrate","multiplied","normalized"))
    m2,f2,g2,sM,sF,sG=n["normalized"](R,early,r)
    require(all(s!=E(0) for s in (sM,sF,sG)) and m2==M*sM and f2==F*sF and g2==guard*sG
            and m2.gcd(f2)==g and g2.gcd(g).is_one(),"two normalized pair and guard transports")

    names=("product_polys","primitive","cleared_omegas","companion_polynomial",
           "standard_fifth","direct_fifth")
    cleared=read(fs[PILOT],"pilot.py",PILOT_SOURCE,names)
    ordinary=read(fs[PILOT],"pilot.py",PILOT_SOURCE,names)
    ordinary["cleared_omegas"]=ordinary_omegas
    V=R.gen()*R(data["j6"])
    Kc=cleared["standard_fifth"](R,W,early,r,V)
    Kc2,afc=cleared["direct_fifth"](R,early,r,V,omitted)
    Ko=ordinary["standard_fifth"](R,W,early,r,V)
    Ko2,afo=direct_ordinary(R,W,early,r,V,omitted,cleared["primitive"])
    scalar=(a*b*u*(a-b)*(a-u)*(b-u))**3
    require(scalar!=E(0),"Hermite clearing unit")
    require(Kc==Kc2 and Ko==Ko2 and Kc==Ko*scalar**3 and
            len(afc)==len(afo)==3 and all(f.degree()<=1 for f in afc+afo) and
            all(x==y*scalar for x,y in zip(afc,afo)),
            "cleared and ordinary independent fifth constructions")
    require(Ko.degree()<=3 and Kc.degree()<=3,"padded fifth degree cap")
    require(all(Ko[i]**Q==Ko[i] for i in range(Ko.degree()+1)),"ordinary fifth descends to parameter field")
    require(scalar**Q==scalar and all(Kc[i]**Q==Kc[i] for i in range(Kc.degree()+1)),
            "even early permutation preserves the cleared scalar")
    triple=g.gcd(Ko)
    require(triple==g.gcd(Kc)==g.gcd(Ko2)==g.gcd(Kc2)==m2.gcd(f2).gcd(Ko),"exact triple gcd")
    require(triple.is_monic() and 0<=triple.degree()<=2 and triple.gcd(guard).is_one(),
            "retained finite guard audit")
    # Independent point-set union via gcd with each of the three factors.
    U=R.one()
    component=[]
    for f in afo:
        h=g.gcd(f)
        component.append(h)
        U=pair["exact_div"](U*h,U.gcd(h))
    require(U==triple,"point-set union using square-free pair gcd")
    coeff=pair["full_coeff"]
    report=pair["report"]
    arr=lambda f:coeff(f,DEG)
    elem=lambda v:pair["extensions_array"](v,DEG)
    report("f11 fifth actual orbit",{"representative":FIRST,"orbit":ORBIT,"omitted":OMITTED,
                                    "field_modulus_sha256":MODULUS,"pair_coverage_sha256":COVERAGE,
                                    "finite_pair_gcd":arr(g),"infinity":False,
                                    "guard_zero_degree":0,"pair_evaluations":1})
    report("two fifth normalizations",{"M_multiplier":elem(sM),"F_multiplier":elem(sF),
                                       "guard_multiplier":elem(sG),"ordinary_K":arr(Ko),
                                       "cleared_K":arr(Kc),"Hermite_scalar":elem(scalar),
                                       "ordinary_factors":[arr(f) for f in afo],
                                       "cleared_factors":[arr(f) for f in afc],
                                       "each_finite_component":[arr(z) for z in component]})
    report("finite survivor",{"degree":triple.degree(),"coefficients":arr(triple),
                              "sha256":pair["hs"](arr(triple)),
                              "selected_component_excluded":triple.is_one(),
                              "guard_zero_or_infinity_dropped":0,
                              "geometric_candidates":triple.degree()})
    report("retained complements",carry)
    report("scope",{"selected_f11_residue_excluded":triple.is_one(),
                    "removed_necessary_residue_mass":66 if triple.is_one() else 0,
                    "remaining_necessary_residue_mass":666 if triple.is_one() else 732,
                    "no_change_to_unrestricted_stage_bound":True})
    if triple.is_one():
        print("Only the degree-eleven residue component is excluded in this fixed chart.")
    else:
        print("A finite residue pair survives; the degree-eleven component has not been removed.")
    print("No other parameter component, jets, valuation, or lift evaluated.")


if __name__=="__main__":
    main()
