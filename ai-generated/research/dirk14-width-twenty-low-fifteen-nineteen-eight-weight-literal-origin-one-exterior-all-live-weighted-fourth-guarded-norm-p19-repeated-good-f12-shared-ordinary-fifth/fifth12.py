#!/usr/bin/env python3
"""One ordinary shared fifth companion, computed entirely over the f12 base."""

import ast
import json
import runpy
from hashlib import sha256
from os import environ,pathsep
from pathlib import Path
from sys import argv

P,BASE=19,12
BASE_NAME="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-"
PREFIX="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-"
PILOT=BASE_NAME+"cubic-residue-p19-pilot"
BRIDGE=PREFIX+"repeated-good-f12-one-quadratic-bridge"
PINS={
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-cubic-residue-p19-pilot": "0822a5d028edab2b61b6c90a6b020fc99cdfd4dd5d2d7e497113aee9748aee3d",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f12-fixed-pairs": "4665ac9d93fd6d9c710e0d8106939d1529ce17811dca130e34db12ea4c6e1784",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f12-ground-type-preflight": "e5a29e158a693bc5b19a2839c488044b7a2c0ccf01fdcfcfeef24c512f2a17fe",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f12-one-quadratic-bridge": "cf1a13708c280420ba15a17eb95615e55372f2eb403a6e893f3f26d509a36be2",
    "dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-two-cubic-resultant-p19-preflight": "b680a708842d4b69bc318cc3ee53c4a0b324ded71c5328eb453ec55418376beb",
}
BRIDGE_SOURCE="97d9633514eb69527b4370d717da9fe87e91aad01a0563ad4203b5148a26399d"
BRIDGE_OUT="c9ba0d89b0f358c6ec915c4dd9d44a12d28ce566c88f982cbe714bc52f821226"
PILOT_SOURCE="fa3d1f8d4392cb5a383f03fb3fe25931118da55aac2e2ed2e19989e57efcb6d1"
SHARED=[[1,0,5,6],[1,5,0,6],[1,6,0,5]]


def need(x,where,info=None):
    if not x:
        raise ValueError((where,info))


def sha(x):
    return sha256(x).hexdigest()


def checked():
    here=Path(__file__).resolve().parent
    rows=(here/"PINNED.tsv").read_text().splitlines()
    need(rows[0]=="packet\tmanifest_sha256" and len(rows)==len(PINS)+1,"pin header")
    need(dict(s.split("\t") for s in rows[1:])==PINS,"pin rows")
    roots=tuple(Path(x).resolve() for x in
                environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
    pars={n:next(root/n for root in roots if (root/n/"SHA256SUMS").is_file() and
                 sha((root/n/"SHA256SUMS").read_bytes())==d) for n,d in PINS.items()}
    src=pars[BRIDGE]/"bridge12.py"
    out=(pars[BRIDGE]/"expected.txt").read_bytes()
    need(sha(src.read_bytes())==BRIDGE_SOURCE and sha(out)==BRIDGE_OUT and
         (pars[BRIDGE]/"expected.stderr").read_bytes()==b"","exact shared pair receipt")
    b=runpy.run_path(str(src),run_name="f12_quadratic_bridge_math")
    fixed,flines=b["pinned"]()
    lines=out.decode("ascii").splitlines()
    scope=fixed["only"](lines,"order conclusion ")
    record=fixed["only"](lines,"quadratic bridge ")
    need(scope=={"fixed_paid":2,"each_conjugate_lower":2,"saturated_total":6,
                 "common_finite_gcd_degree_each":2,"derived_rank_each":4,
                 "other_moving_orbits_nonvanishing_by_budget":203,
                 "other_moving_orbits_open":0,"fixed_other_already_rank_six":11,
                 "finite_guard_zero_cases_removed":0,"infinity_cases_removed":0},
         "exact six-order exhaustion")
    need([record["fixed"],record["representative"],record["conjugate"]]==SHARED and
         record["common_quadratic_divides_both_projections"] and not record["bridge_pair_infinity"]
         and record["F0_remainder"]==[]==record["F1_remainder"] and record["extension_contexts"]==0,
         "three shared finite supports")
    carry=fixed["only"](lines,"unchanged complements ")
    need(carry==b["FIXED_LEDGER"],"exact complements carried")
    E,R,t,li,qs,_=b["base"](fixed,flines)
    def decode(coeff):
        return fixed["poly_from_rows"](coeff,t,E,R)
    g=decode(record["g"])
    norm=decode(record["guard_norm_mod_g"])
    fix=fixed["only"](flines,"fixed survivor ")
    guard_fixed=decode(fix["guard"])
    need(g.is_monic() and g.degree()==2 and g.gcd(g.derivative()).is_one() and
         g==decode(fix["finite_gcd"]) and g==decode(record["definitely_guard_unit_on_both_conjugates_on_g"])
         and decode(record["possible_guard_zero_on_either_conjugate_on_g"]).is_one()
         and g.gcd(guard_fixed).is_one() and g.gcd(norm).is_one() and not fix["infinity"],
         "same quadratic guard-unit support for all three")
    pilot=pars[PILOT]/"pilot.py"
    cps=pilot.read_bytes()
    need(sha(cps)==PILOT_SOURCE,"exact prior fifth determinant")
    fn=[x for x in ast.parse(cps).body if isinstance(x,ast.FunctionDef) and
        x.name=="companion_polynomial"]
    need(len(fn)==1,"exact companion determinant ingress")
    env={}
    exec(compile(ast.Module(body=fn,type_ignores=[]),str(pilot),"exec"),env)
    return fixed,E,R,li,qs,g,carry,env["companion_polynomial"]


def coef(f,i,E):
    return f[i] if i<=f.degree() else E(0)


def prim(R,E,f):
    out=R([E(0)]+[f[i]*E(pow(i+1,-1,P)) for i in range(f.degree()+1)])
    need(out.derivative()==f and coef(out,0,E)==E(0),"exact primitive")
    return out


def inv_residue(R,a,mod):
    h,b,c=a.xgcd(mod)
    need(h.is_one() and a*b+mod*c==R.one() and (a*b)%mod==R.one(),"Hermite clock unit")
    return b%mod


def trace(E,x,mod):
    a=x%mod
    d=mod.degree()
    if d==1:
        return coef(a,0,E)
    if d==2:
        return 2*coef(a,0,E)-mod[1]*coef(a,1,E)
    need(d==3,"small early trace",d)
    return (3*coef(a,0,E)-mod[2]*coef(a,1,E)+
            (mod[2]**2-2*mod[1])*coef(a,2,E))


def traces(R,E,r,T,mod,V,primitives):
    # s is formal in the finite etale algebra of early labels.  All three
    # coefficient polynomials below represent T(Z)/(Z-s) in that algebra.
    s=R.gen()%mod
    a=(s+T[2])%mod
    b=(a*s+T[1])%mod
    need((b*s+T[0])%mod==R.zero(),"formal early quotient constant")
    t1=T.derivative()%mod
    t2=T.derivative().derivative()%mod
    pr=(b+a*r+r*r)%mod
    rp=pr*r
    guard=(s**3*t1**3)%mod
    unit=inv_residue(R,guard,mod)
    er=(2*pr+2*r*(2*r+T[2]+s))%mod
    L=((3*s-2*r)*t1-s*(r-s)*t2)%mod
    B=(2*t1+s*t2)%mod
    omega=[(unit*rp*rp*L)%mod,(unit*rp*(rp*B-er*L))%mod]
    vs=V%mod
    ans=[]
    for A0,A1 in primitives:
        p0=((A1%mod)*V(r)-vs*A1(r))%mod
        p1=(vs*A0(r)-(A0%mod)*V(r))%mod
        pair=[]
        for om in omega:
            co=[E(0)]*4
            for i,p in enumerate((p0,p1)):
                for j,z in enumerate((b,a,R.one())):
                    co[i+j]=co[i+j]+trace(E,om*p*z,mod)
            pair.append(R(co))
        ans.append(pair)
    return ans


def companion(fixed,E,R,li,qs,determinant):
    s0,r,e=li
    q_other,q_early=qs
    X=R.gen()
    T=(X-s0)*q_early
    Q=(X-e)*q_other
    Z=X*(X-r)*T
    need(T.degree()==3 and Q.degree()==3 and T.is_monic() and Q.is_monic() and
         T.gcd(T.derivative()).is_one() and Z.gcd(Q).is_one(),
         "exact early and omitted monic factors, disjoint clock units")
    V=X*R(fixed["jacobi"](6))
    primitives=[(prim(R,E,X**i*Z),prim(R,E,X**(i+1)*Z)) for i in (0,1)]
    tr=traces(R,E,r,T,T,V,primitives)
    tr0=traces(R,E,r,T,X-s0,V,primitives)
    tr2=traces(R,E,r,T,q_early,V,primitives)
    need(all(tr[j][i]==tr0[j][i]+tr2[j][i] for j in (0,1) for i in (0,1)),
         "cubic trace equals fixed term plus formal quadratic trace")
    u=[]
    for A0,A1 in primitives:
        u.append(V(r)*(A1-X*A0)-V*(A1(r)-X*A0(r)))
    L=[]
    for i in (0,1):
        L_i=u[0]*tr[1][i]-u[1]*tr[0][i]
        need(L_i.degree()<=11,"fifth numerator degree cap",i)
        A=fixed["exact"](L_i,Z)
        need(A.degree()<=6,"monic exact fifth quotient degree cap",i)
        L.append(A)
    L0,L1=L
    K=determinant(R,Q,L0%Q,L1%Q)
    factor=R([L0(e),L1(e)])
    A,B=L0%q_other,L1%q_other
    C0=R([coef(A,0,E),coef(B,0,E)])
    C1=R([coef(A,1,E),coef(B,1,E)])
    quad_norm=C0*C0-(C0*C1)*q_other[1]+(C1*C1)*q_other[0]
    need(K==factor*quad_norm and K.degree()<=3 and factor.degree()<=1 and quad_norm.degree()<=2,
         "omitted algebra determinant agrees with fixed factor times quadratic norm")
    return K,factor,quad_norm,tr,L


def main():
    need(len(argv)==1,"one shared ordinary fifth entry point only")
    fixed,E,R,li,qs,g,carry,det=checked()
    K,factor,quad,tr,aff=companion(fixed,E,R,li,qs,det)
    h=g.gcd(K)
    a=g.gcd(factor)
    b=g.gcd(quad)
    need(h.is_monic() and 0<=h.degree()<=2 and
         fixed["exact"](a*b,a.gcd(b))==h,"finite common points exact norm versus gcd union")
    co=lambda x:fixed["coeff"](x,BASE)
    fixed["report"]("shared ordinary fifth",{
        "base_degree":BASE,"roles":SHARED,"early_root_indices":[0,5,6],"fourth_root_index":1,
        "omitted_root_indices":[2,3,4],"guard_zero_and_infinity_from_pair":0,
        "trace_banks":[[co(p) for p in a] for a in tr],
        "ordinary_affine_clock_coefficients":[co(p) for p in aff],
        "K":co(K),"fixed_omitted_factor":co(factor),"quadratic_omitted_norm":co(quad),
        "component_gcd_degrees":[a.degree(),b.degree()],"fifth_calculations":1,
        "native_degree24_contexts":0})
    fixed["report"]("finite survivor",{"degree":h.degree(),"coefficients":co(h),
                                       "sha256":fixed["hs"](co(h)),"f12_excluded":h.is_one()})
    fixed["report"]("preserved complements",carry)
    fixed["report"]("scope",{"selected_f12_residue_excluded":h.is_one(),
                              "removed_necessary_residue_mass":72 if h.is_one() else 0,
                              "raw_necessary_residue_mass":594 if h.is_one() else 666,
                              "separately_joined_necessary_residue_mass":570 if h.is_one() else 642,
                              "no_unrestricted_bound_change":True})
    if h.is_one():
        print("Only the degree-twelve residue component is excluded in this fixed chart.")
    else:
        print("At least one finite residue candidate survives; the whole f12 component remains.")
    print("No other parameter, degree-24 context, jet, valuation, or lift evaluated.")


if __name__=="__main__":
    main()
