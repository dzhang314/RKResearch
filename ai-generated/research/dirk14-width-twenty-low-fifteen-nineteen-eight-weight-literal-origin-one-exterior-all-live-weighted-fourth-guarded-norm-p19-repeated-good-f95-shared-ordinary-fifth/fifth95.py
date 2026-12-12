#!/usr/bin/env python3
"""One f95 ordinary fifth companion; the entire omitted cubic stays formal."""

import ast
import json
import runpy
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
from sys import argv

from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx,nmod_poly

P,N=19,95
BASE="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-"
PREFIX="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-"
PILOT=BASE+"cubic-residue-p19-pilot"
F12=PREFIX+"repeated-good-f12-shared-ordinary-fifth"
FIXED=PREFIX+"repeated-good-f95-four-fixed-groups"
G95=PREFIX+"repeated-good-f95-ground-orbit-preflight"
PRIME="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-projective-nineteen-complete"
PINS={
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-cubic-residue-p19-pilot": "0822a5d028edab2b61b6c90a6b020fc99cdfd4dd5d2d7e497113aee9748aee3d",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f12-shared-ordinary-fifth": "10360a3d7f47d0182bb27101df9fefe9453f7d46910e6b898da3d96b32654297",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f95-four-fixed-groups": "fdb3bd81da8238cf8f5a7f985d657f1a61887bb6b904fffc54a3a84b2ce1e60c",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f95-ground-orbit-preflight": "34761453376104ebd5b22f80a47aba7da20d24f1d6a5fa0ecaa6bf12467144e1",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-projective-nineteen-complete": "c9df3573ad1756b85fddf5bcad23d18b4631db25f1f84d7099d633b6aa964c3c",
}
PILOT_SRC="fa3d1f8d4392cb5a383f03fb3fe25931118da55aac2e2ed2e19989e57efcb6d1"
F12_SRC="ec2fda97dbdcc331f70a598ea5fc369dc01e77719fb41e04d06f5779217568fb"
FIXED_SRC="5daca7ae917d7d31338e9ca05368e57555c5b6440217146253b3ad6e56b0c3f8"
FIXED_OUT="f62fb4c0bd685a6f68c0c895f19054f7a4d6517d69f3c7d97b8631f9dd1e4d73"
G95_OUT="70e62c435ada8d61f39567b6a3bec6f507723d5068929c3b996aac5d9ef99c9c"
F95="9be2f40ea8d9d020a0ce7e9d4e0285213afdbac3f54e5dda1d280da9988f4bdd"
RAW="0d6952956699c1c602d575d11b4cd11b43e0149d1af8f73a259dd524453478f4"
JOINED="a0139ec78c3018a57ded8d1fac495331aa30be02d836a9b221a4aa63d98202c2"
PRIME_PART="1ca00bb5872f9c043767839d1f96d9af22fc1e8bfb14ba81b643e27006929962"


def need(x,label,data=None):
    if not x:
        raise ValueError((label,data))


def sha(x):
    return sha256(x).hexdigest()


def checked_folders():
    here=Path(__file__).resolve().parent
    rows=(here/"PINNED.tsv").read_text().splitlines()
    need(rows[0]=="packet\tmanifest_sha256" and len(rows)==len(PINS)+1,"exact pin header")
    need(dict(line.split("\t") for line in rows[1:])==PINS,"exact pin list")
    roots=tuple(Path(s).resolve() for s in
                environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
    return {n:next(r/n for r in roots if (r/n/"SHA256SUMS").is_file() and
                  sha((r/n/"SHA256SUMS").read_bytes())==d) for n,d in PINS.items()}


def checked_stdout(folder,dig):
    b=(folder/"expected.txt").read_bytes()
    need(sha(b)==dig and (folder/"expected.stderr").read_bytes()==b"","exact archived stdout",folder.name)
    return b.decode("ascii").splitlines()


def poly_rows(rows,t,E,R,x):
    return R([x["elem"](v,t,E) for v in rows]) if rows else R.zero()


def load_helpers(path,dig,names,scope):
    s=path.read_bytes()
    need(sha(s)==dig,"exact companion helper source",path.name)
    functions=[n for n in ast.parse(s).body if isinstance(n,ast.FunctionDef) and n.name in names]
    need(len(functions)==len(names) and {f.name for f in functions}==names,
         "exact selected helper AST",sorted(names))
    exec(compile(ast.Module(body=functions,type_ignores=[]),str(path),"exec"),scope)
    return scope


def inputs():
    paths=checked_folders()
    sf=paths[FIXED]/"fixed95.py"
    need(sha(sf.read_bytes())==FIXED_SRC,"pinned fixed group helpers")
    fx=runpy.run_path(str(sf),run_name="f95_fixed_groups_math")
    g95=checked_stdout(paths[G95],G95_OUT)
    labels=checked_stdout(paths[FIXED],FIXED_OUT)
    get=fx["only"]
    fp=get(g95,"selected f95 ")
    f=fp["coefficients"]
    need(fp["degree"]==N and fp["multiplicity"]==6 and fp["coefficients_sha256"]==F95
         and len(f)==N+1 and f[-1]==1 and fx["hs"](f)==F95 and
         all(type(x) is int and 0<=x<P for x in f),"canonical selected f95")
    ledger=get(labels,"unchanged complements ")
    need(ledger=={"selected_sha256":F95,"raw_degree":594,"raw_sha256":RAW,
        "joined_degree":570,"joined_sha256":JOINED,"separately_excluded_prime_field_mass":24,
        "removed_in_this_preflight":0},"exact carried raw and joined ledgers")
    summary=get(labels,"fixed group order result ")
    need(summary=={"group_choices":4,"groups_evaluated":3,
                   "groups_shared_divisor":[[0,"linear_plus_quadratic",2]],
                   "lower_charge":6,"exhausted_by_universal_divisors":True,
                   "role_periods_otherwise_unscreened":False,
                   "finite_guard_zero_or_infinity_dropped":0},
         "one entire shared pair group")
    records=[json.loads(s[13:]) for s in labels if s.startswith("group result ")]
    need(len(records)==3 and [x["common_projective_degree"] for x in records]==[0,0,2],
         "only the recorded third group saturates")
    group=records[-1]
    need(group["r_index"]==0 and group["kind"]=="linear_plus_quadratic" and
         group["common_infinity_multiplicity"]==0 and group["formal_order_lower_charge"]==6,
         "exact finite shared group")
    base=fmpz_mod_poly_ctx(P)
    E=fq_default_ctx(modulus=base(f),var="t",fq_type="FQ_NMOD")
    R=fq_default_poly_ctx(E)
    t=E.gen()
    need(E.degree()==N and int(E.order())==P**N,"only exact degree-95 parameter field")
    E0=E(0)
    decode=lambda z:poly_rows(z,t,E,R,fx)
    base_info=get(labels,"base factor data ")
    need(base_info["absolute_degree"]==N and base_info["relative_extension_contexts"]==0 and
         len(base_info["fixed_roots"])==2,"only two fixed clocks in the actual base")
    r,s0=[fx["elem"](x,t,E) for x in base_info["fixed_roots"]]
    need(r!=E0 and s0!=E0 and r!=s0 and r==fx["elem"](group["r"],t,E),
         "fixed index zero is a nonzero clock, not the origin")
    quad=decode(base_info["quadratic"])
    Q=decode(base_info["cubic"])
    X=R.gen()
    tau=(X-s0)*quad
    typ=get(g95,"ground septic type ")
    W=decode(typ["septic"])
    need(typ["relative_degrees"]==[1,1,2,3] and tau==decode(group["early_cubic"]) and
         quad.degree()==2 and Q.degree()==3 and quad.is_monic() and Q.is_monic() and
         W==(X-r)*tau*Q and W.gcd(W.derivative()).is_one() and W[0]!=E0,
         "actual early linear-plus-quadratic and omitted whole cubic")
    Dv=X*(X-r)*tau
    need(Dv.gcd(Q).is_one() and tau.gcd(tau.derivative()).is_one(),"disjoint replica clock units")
    forms=[decode(group["M"]),*[decode(x) for x in group["F_coeffs"]]]
    g=decode(group["common_finite_gcd"])
    gg=forms[0].monic()
    for v in forms[1:]:
        gg=gg.gcd(v)
    need(gg==g and g.degree()==2 and g.is_monic() and g.gcd(g.derivative()).is_one() and
         g==decode(group["finite_radical"])==decode(group["definite_guard_unit_in_all_slots"]) and
         decode(group["possible_guard_zero_in_some_slot"]).is_one() and
         g.gcd(decode(group["guard_norm_mod_radical"])).is_one() and
         any(v.degree()==3 for v in forms),"exact finite common quadratic, no infinity or guard zero")
    # The separate prime-field theorem is a checked endpoint, not replayed.
    # Confirm that its three linear residues account for precisely the raw leftover factor.
    x=nmod_poly([0,1],P)
    scalar=x-12
    linears=(x-14)*(x-17)
    need(scalar==nmod_poly([7,1],P) and linears==nmod_poly([10,7,1],P),
         "exact previously excluded prime-field factors")
    prime=scalar**12*linears**6
    j=nmod_poly(f,P)**6
    vals=lambda z:[int(z[i]) for i in range(z.degree()+1)]
    need(prime.degree()==24 and j.degree()==570 and prime.gcd(j)==nmod_poly([1],P) and
         fx["hs"](vals(prime))==PRIME_PART and fx["hs"](vals(j))==JOINED and fx["hs"](vals(prime*j))==RAW,
         "raw = separately excluded prime-field factor times joined f95 power")
    helpers=load_helpers(paths[F12]/"fifth12.py",F12_SRC,
                {"coef","prim","inv_residue","trace","traces"},{"P":P,"need":need})
    det=load_helpers(paths[PILOT]/"pilot.py",PILOT_SRC,{"companion_polynomial"},{})
    return fx,E,R,r,s0,quad,tau,Q,Dv,g,ledger,vals(prime),helpers,det["companion_polynomial"]


def power_trace_norm(R,E,Q,L0,L1,trace):
    # The lists below are coefficients by D-degree of z^i modulo Q in X.
    x,y=L0%Q,L1%Q
    v=[R.one()]
    traces=[]
    for i in (1,2,3):
        next_=[R.zero() for _ in range(i+1)]
        for j,a in enumerate(v):
            next_[j]=(next_[j]+a*x)%Q
            next_[j+1]=(next_[j+1]+a*y)%Q
        v=next_
        tr=R([trace(E,a,Q) for a in v])
        need(tr.degree()<=i,"formal trace power degree",i)
        traces.append(tr)
    a,b,c=traces
    norm=(a**3-a*b*3+c*2)*E(pow(6,-1,P))
    need(norm.degree()<=3,"Newton norm degree")
    return norm,traces


def main():
    need(len(argv)==1,"single shared ordinary fifth entry")
    fx,E,R,r,s0,q_early,tau,Q,Dv,g,carry,prime,fun,det=inputs()
    X=R.gen()
    V=X*R(fx["jacobi"](6))
    primitives=[(fun["prim"](R,E,X**j*Dv),fun["prim"](R,E,X**(j+1)*Dv)) for j in (0,1)]
    tr=fun["traces"](R,E,r,tau,tau,V,primitives)
    l=fun["traces"](R,E,r,tau,X-s0,V,primitives)
    q=fun["traces"](R,E,r,tau,q_early,V,primitives)
    need(all(tr[j][i]==l[j][i]+q[j][i] for j in (0,1) for i in (0,1)),
         "cubic early trace agrees with fixed linear plus formal quadratic")
    own=[]
    for A0,A1 in primitives:
        own.append((A1-X*A0)*V(r)-V*(A1(r)-X*A0(r)))
    aff=[]
    for i in (0,1):
        L=own[0]*tr[1][i]-own[1]*tr[0][i]
        need(L.degree()<=11,"exact original fifth numerator cap",i)
        a=fx["exact"](L,Dv)
        need(a.degree()<=6,"monic fifth quotient cap",i)
        aff.append(a)
    L0,L1=aff
    K=det(R,Q,L0%Q,L1%Q)
    alt,powers=power_trace_norm(R,E,Q,L0,L1,fun["trace"])
    need(K==alt and K.degree()<=3,"whole omitted cubic determinant equals Newton trace norm")
    h=g.gcd(K)
    need(h==g.gcd(alt) and h.is_monic() and 0<=h.degree()<=2,"exact common finite support")
    co=fx["co"]
    fx["report"]("shared ordinary fifth",{
        "base_degree":N,"fixed_fourth_clock_index":0,"fixed_early_clock_index":1,
        "whole_omitted_cubic":co(Q),"same_three_role_support":co(g),
        "trace_banks":[[co(a) for a in bank] for bank in tr],
        "ordinary_affine_clock_coefficients":[co(a) for a in aff],
        "power_traces":[co(a) for a in powers],"ordinary_K":co(K),
        "determinant_and_Newton_norm_agree":True,"guard_zero_and_infinity_from_pair":0,
        "native_relative_extension_contexts":0,"fifth_calculations":1})
    fx["report"]("finite survivor",{"degree":h.degree(),"coefficients":co(h),"sha256":fx["hs"](co(h)),
                                     "f95_excluded":h.is_one()})
    fx["report"]("unchanged input ledgers",carry)
    fx["report"]("separate prime-field factor",{"degree":24,"coefficients":prime,
        "sha256":PRIME_PART,"roots":[12,14,17],"multiplicities":[12,6,6],
        "already_excluded_by_separate_prime_field_result":True})
    fx["report"]("scope",{"selected_f95_residue_excluded":h.is_one(),
        "removed_good_residue_mass":570 if h.is_one() else 0,
        "raw_necessary_residue_mass":24 if h.is_one() else 594,
        "separately_joined_necessary_residue_mass":0 if h.is_one() else 570,
        "this_full_fixed_chart_excluded_with_prior_joins":h.is_one(),
        "no_unrestricted_bound_change":True})
    if h.is_one():
        print("This fixed real chart is excluded only with the separate prime-field join.")
    else:
        print("A finite good-residue candidate survives; the remaining factor is retained.")
    print("No relative extension, other parameter, lift, or stage-bound change.")


if __name__=="__main__":
    main()
