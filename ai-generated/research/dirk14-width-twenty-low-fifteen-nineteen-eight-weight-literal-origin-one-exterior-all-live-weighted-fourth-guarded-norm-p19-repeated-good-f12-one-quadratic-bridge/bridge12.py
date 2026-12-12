#!/usr/bin/env python3
"""The one same-triple formal quadratic role bridge for repeated-good f12."""

import json
import runpy
from hashlib import sha256
from math import prod
from os import environ,pathsep
from pathlib import Path
from sys import argv

PREFIX="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-"
FIXED=PREFIX+"repeated-good-f12-fixed-pairs"
PINS={
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f12-fixed-pairs": "4665ac9d93fd6d9c710e0d8106939d1529ce17811dca130e34db12ea4c6e1784",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f12-ground-type-preflight": "e5a29e158a693bc5b19a2839c488044b7a2c0ccf01fdcfcfeef24c512f2a17fe",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-two-cubic-resultant-p19-preflight": "b680a708842d4b69bc318cc3ee53c4a0b324ded71c5328eb453ec55418376beb",
}
FIXED_SOURCE="6c3d671d6833bfc453b96ab82fede7be7e7c7d68fac7f97914f747241f95099c"
FIXED_OUT="de38bb44a49f234e3cffc81400f2416685fb3388e229e64976b29f628f87e1e9"
FIXED_RECORDS="867ebdb17eb6042e7247cfad5feca0c5988326a3a7da230d5627f72cdf60125b"
ORBIT_COVERAGE="93b5fdb58ce66592942943f5662040a7e498914cb57e8177d7ddd38d3937e513"
BASE=12
Q=19**BASE
ORIGINAL=(1,0,5,6)
REP=(1,5,0,6)
MATE=(1,6,0,5)
FIXED_LEDGER={
    "selected_sha256":"215cd02fb87e4f156536d49eccc9356cdb3f6d515ec1f33e5a5f8a0deb94f147",
    "selected_mass":72,"raw_degree":666,
    "raw_sha256":"2422975602a367453dfcc8215a3c5505ecbc3ff20c6f531bec1e93d7dfef3d91",
    "joined_degree":642,
    "joined_sha256":"e6f346306c6e5caed8e122bcb60c5cf859fed4ccd825d84ec78075074a0d7749",
    "raw_other_degree":594,
    "raw_other_sha256":"0d6952956699c1c602d575d11b4cd11b43e0149d1af8f73a259dd524453478f4",
    "joined_other_degree":570,
    "joined_other_sha256":"a0139ec78c3018a57ded8d1fac495331aa30be02d836a9b221a4aa63d98202c2",
    "no_f12_exclusion":True
}


def need(x,where,info=None):
    if not x:
        raise ValueError((where,info))


def sha(x):
    return sha256(x).hexdigest()


def pinned():
    here=Path(__file__).resolve().parent
    lines=(here/"PINNED.tsv").read_text().splitlines()
    need(lines[0]=="packet\tmanifest_sha256" and len(lines)==len(PINS)+1,"exact pins header")
    need(dict(s.split("\t") for s in lines[1:])==PINS,"exact pins rows")
    roots=tuple(Path(s).resolve() for s in
                environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
    dirs={n:next(r/n for r in roots if (r/n/"SHA256SUMS").is_file()
                 and sha((r/n/"SHA256SUMS").read_bytes())==di) for n,di in PINS.items()}
    src=dirs[FIXED]/"fixed12.py"
    out=(dirs[FIXED]/"expected.txt").read_bytes()
    need(sha(src.read_bytes())==FIXED_SOURCE and sha(out)==FIXED_OUT and
         (dirs[FIXED]/"expected.stderr").read_bytes()==b"","fixed exact source and stdout")
    return runpy.run_path(str(src),run_name="fixed12_math"),out.decode("ascii").splitlines()


def base(m,lines):
    f,typ,form=m["data"]()
    E,R=m["get_field"](f,BASE,"t")
    t=E.gen()
    decode=lambda p:m["poly_from_rows"](p,t,E,R)
    coeffs=m["only"](lines,"base factors ")
    need(coeffs["parameter_degree"]==BASE and not coeffs["native_absolute_24_constructed"],
         "actual base-only receipt")
    ls=[m["evaluate"](a,t,E) for a in coeffs["linears"]]
    qs=[decode(a) for a in coeffs["quadratics"]]
    x=R.gen()
    W=decode(typ["monic_coefficients"])
    Wx=decode(typ["X_to_q_coefficients"])
    need(len(ls)==3 and len(set(tuple(m["basis"](z,BASE)) for z in ls))==3
         and all(z!=E(0) and z**Q==z for z in ls),"three actual fixed nonzero roots")
    need(len(qs)==2 and all(q.is_monic() and q.degree()==2 and q[0]!=E(0) for q in qs)
         and qs[0].gcd(qs[1]).is_one(),"two disjoint nonzero quadratics")
    need(W.degree()==7 and W.is_monic() and W.gcd(W.derivative()).is_one() and
         prod((x-z for z in ls),start=R.one())*qs[0]*qs[1]==W and
         x.pow_mod(Q,W)==Wx,"sealed hull and Frobenius polynomial")
    for q in qs:
        y=x%q
        z=y.pow_mod(Q,q)
        need(q.gcd(z-y).is_one() and z.pow_mod(Q,q)==y,"actual irreducible quadratic")
    return E,R,t,ls,qs,form


def recovered_fixed(m,lines,E,R,t,ls,qs,form):
    row=m["only"](lines,"fixed certification ")
    need(row=={"orbit_coverage_sha256":ORBIT_COVERAGE,"fixed":12,"moving":204,"all_roles":420,
               "fixed_rank_histogram":[[4,1],[6,11]],"fixed_vanishing_roles":1,
               "fixed_corank_charge":2,"remaining_formal_order_budget_upper":4,
               "moving_nonvanishing_by_budget":0,"moving_open":204,"moving_evaluated":0,
               "survivor_records_sha256":FIXED_RECORDS},"exact fixed census and charge")
    s=[json.loads(x[15:]) for x in lines if x.startswith("fixed survivor ")]
    need(len(s)==1 and m["hs"](s)==FIXED_RECORDS and tuple(s[0]["representative"])==ORIGINAL,
         "sole fixed survivor")
    need(m["only"](lines,"complements unchanged ")==FIXED_LEDGER,"carry prior complement ledgers")
    M,F,G=m["fixed_forms"](form,R,E,ls,qs,ORIGINAL)
    rank,record=m["pair_info"](M,F,G,E,R,ORIGINAL)
    # The pinned receipt parsed JSON arrays; the recomputed representative is a tuple.
    need(rank==4 and m["js"](record)==m["js"](s[0]) and
         not s[0]["infinity"] and not s[0]["all_projective"],"fixed role replay")
    g=M.gcd(F)
    need(g.degree()==2 and g.is_monic() and g.gcd(g.derivative()).is_one() and
         g.gcd(G).is_one(),"fixed finite quadratic and guard support")
    return M,g


def moving_projections(m,R,E,ls,q,form):
    # Use precisely (r,u;{a,b})=(fixed 1,Y;{fixed 0,-A-Y}).
    Y=R.gen()
    A=q[1]
    C=R([ls[0]])
    r=R([ls[1]])
    g0=[]
    for j in range(8):
        H=form(m["DiagonalValue"](R([E(j)])),(C,-A-Y,Y),r)
        projections=[h%q for h in H]
        need(all(z.degree()<=1 for z in projections),"formal quadratic remainder basis",j)
        g0.append([[m["coef"](z,k,E) for k in range(2)] for z in projections])
    # No inversions except fixed prime-field Lagrange factors in interpolate.
    return [tuple(m["interpolate"](R,E,[a[i][k] for a in g0],d) for k in (0,1))
            for i,d in enumerate((3,3,6))]


def main():
    need(len(argv)==1,"one formal moving representative only")
    m,lines=pinned()
    E,R,t,ls,qs,form=base(m,lines)
    M,g=recovered_fixed(m,lines,E,R,t,ls,qs,form)
    orbits,_=m["all_orbits"]()
    note=dict(orbits)
    need(m["hs"](orbits)==ORBIT_COVERAGE and note[REP]==[REP,MATE] and note[ORIGINAL]==[ORIGINAL],
         "literal one moving orbit from the same early triple")
    q=qs[1]
    (m0,m1),(f0,f1),(h0,h1)=moving_projections(m,R,E,ls,q,form)
    need(m0==M and m1.is_zero(),"same early rooted set preserves M exactly")
    rf0,rf1=f0%g,f1%g
    common=rf0.is_zero() and rf1.is_zero()
    pole=all(m["coef"](h,3,E)==E(0) for h in (m0,f0,f1))
    norm=(h0*h0-(h0*h1)*q[1]+(h1*h1)*q[0])%g
    possible=g.gcd(norm)
    definite=m["exact"](g,possible)
    need(possible.is_monic() and definite.is_monic() and definite.gcd(norm).is_one(),
         "quadratic guard norm partition")
    part=lambda h:m["coeff"](h,BASE)
    m["report"]("quadratic bridge",{
        "base_degree":BASE,"quadratic_modulus":part(q),
        "fixed":ORIGINAL,"representative":REP,"conjugate":MATE,
        "g":part(g),"M0":part(m0),"M1":part(m1),"F0":part(f0),"F1":part(f1),
        "F0_remainder":part(rf0),"F1_remainder":part(rf1),
        "guard0":part(h0),"guard1":part(h1),"guard_norm_mod_g":part(norm),
        "possible_guard_zero_on_either_conjugate_on_g":part(possible),
        "definitely_guard_unit_on_both_conjugates_on_g":part(definite),
        "common_quadratic_divides_both_projections":common,"bridge_pair_infinity":pole,
        "formal_moving_representatives":1,"extension_contexts":0})
    if common:
        need(not pole,"a further common infinity would exceed the exact six orders")
        # The fixed corank two plus two moving copies with finite gcd degree
        # >=2 reaches the entire known formal order. No rank/roots are guessed.
        m["report"]("order conclusion",{
            "fixed_paid":2,"each_conjugate_lower":2,"saturated_total":6,
            "common_finite_gcd_degree_each":2,"derived_rank_each":4,
            "other_moving_orbits_nonvanishing_by_budget":203,
            "other_moving_orbits_open":0,"fixed_other_already_rank_six":11,
            "finite_guard_zero_cases_removed":0,"infinity_cases_removed":0})
    else:
        m["report"]("order conclusion",{
            "fixed_paid":2,"saturation_not_earned":True,
            "moving_orbits_dispatched":0,"moving_orbits_open":204,
            "finite_guard_zero_cases_removed":0,"infinity_cases_removed":0})
    m["report"]("unchanged complements",FIXED_LEDGER)
    print("No fifth companion, jet, other moving representative, parameter exclusion, or lift.")


if __name__=="__main__":
    main()
