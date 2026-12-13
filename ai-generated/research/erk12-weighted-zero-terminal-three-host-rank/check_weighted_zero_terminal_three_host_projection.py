#!/usr/bin/env python3
"""Held adapter to the immutable three-host rank checker for actual terminal clocks 0,1."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

BASE="ai-generated/research/"
CO="erk12-live-terminal-rho-saturated-h5-coefficients/"
WE="erk12-weighted-zero-terminal-contact-eg/"
RA="erk12-live-terminal-rho-unpaid-h5-three-host-zero-free/"
MO="erk12-live-terminal-rho-regular-h5-projection/"
CO_REC,CO_MAN=CO+"receipt.json",CO+"SHA256SUMS"
WE_REC,WE_MAN=WE+"receipt.json",WE+"SHA256SUMS"
RA_CHECK,RA_MAN=RA+"check_unpaid_h5_three_host_zero_free.py",RA+"SHA256SUMS"
MO_CHECK,MO_PROOF=MO+"check_regular_h5_projection.py",MO+"written-regular-h5-projection.md"
PROOF="009337ca964013e361d673d8547cca1973825b6d2dd64c73e6a74212f60a5f13"
WE_CHECK="b9ce6ff2fddf046faf3812f2958663b26bfdd6ef71429c6d90abd6747f361062"
WE_PROOF="28814b8b6609587e202d49bc3d0aa6e8c12aa47b095bc2042e6cb94430cb2c4c"
CO_CHECK="1b53001dd4e11a0c929596f91c41bf3843e8a4f7ca01998f071e484ef08324bf"
PIN={
    CO_REC:"f7514a68ced1e1611e272fe0dd8729a8f4d20b8b28a9a520767b08f9e727ba0c",
    CO_MAN:"4afc4f83b3150db23f0524ca33cf5e90786ec374158ad8033beb30d663a39ac0",
    WE_REC:"cb46e41bb244bcd5cc211d081bcbeb3c255e86c97694ddf2d4e2dbf1c0139d74",
    WE_MAN:"53509e9e615ea04ffba9a49bfd0b7a1ec80a424b409c66b32f0794e81da22429",
    RA_CHECK:"64a94c00323a563dc87c955ea428c557e9c44b5cd0135662ea74078255eefac4",
    RA_MAN:"bd318cfc193b399b638351543a30439523bd1560d875bc18c6eccdf966ce3b00",
    MO_CHECK:"1de0272c3f437016f702fbf1b7da23141f4bb8c6d09d2c1957195cc6e4835613",
    MO_PROOF:"eccbeaed9c37d8aba245c6d38d0b19c0efdd710944ff2ee2b78a438535e8f07a",
}
CAP={"bytes_each":65536,"receipt_bytes":32768,"interval_ops":4600,"integer_divisions":0,
     "register_bits":4096,"dimension":8,"max_row_shift":2048,
     "external_wall_seconds":12,"external_memory_mib":128}
HEX=re.compile(r"-?0x[0-9a-f]+\Z")


def need(ok,why):
    if not ok:
        raise ArithmeticError(why)


def auth(path,digest):
    with path.open("rb") as f:
        raw=f.read(CAP["bytes_each"]+1)
    need(0<len(raw)<=CAP["bytes_each"] and sha256(raw).hexdigest()==digest,
         "pinned bytes: "+str(path))
    return raw


def read(a,v):
    need(isinstance(v,list) and len(v)==2 and all(isinstance(x,str) and len(x)<=1027
         and HEX.fullmatch(x) for x in v),"exact outward dyadic pair")
    a["tick"]("read")
    return a["I"](*(int(x,16) for x in v))


def ingress(repo,proof):
    auth(proof,PROOF)
    raw={k:auth(repo/BASE/k,v) for k,v in PIN.items()}

    def manifest(k):
        return {name:h for h,name in
                (line.split() for line in raw[k].decode("ascii").splitlines())}

    cm,wm,rm=map(manifest,(CO_MAN,WE_MAN,RA_MAN))
    need(cm["receipt.json"]==PIN[CO_REC]
         and cm["check_saturated_h5_coefficients.py"]==CO_CHECK
         and wm["receipt.json"]==PIN[WE_REC]
         and wm["check_weighted_zero_terminal_e_g_guard.py"]==WE_CHECK
         and wm["written-weighted-zero-terminal-contact.md"]==WE_PROOF
         and rm["check_unpaid_h5_three_host_zero_free.py"]==PIN[RA_CHECK],
         "canonical coefficient, weighted-zero and immutable rank manifests")
    c,w=map(json.loads,(raw[CO_REC],raw[WE_REC]))
    need(c["status"]=="SATURATED_H5_COEFFICIENT_ENCLOSURES"
         and c["checker_sha256"]==CO_CHECK and c["endpoint_scale"]=="2^-768"
         and c["moment_scale"]==3600 and c["reverse_read"]["u_system_scale"]==3600**3
         and w["status"]=="NONZERO_WEIGHTED_ZERO_E_G_GUARD"
         and w["checker_sha256"]==WE_CHECK and w["proof_sha256"]==WE_PROOF
         and w["endpoint_scale"]=="2^-768" and w["determinant_scale"]==3600**4
         and w["guard_sign_if_certified"]==-1 and w["total_ops"]==172
         and w["counts"]["divide"]==0 and w["num_extra_moments"]==0
         and w["candidate_or_nodal_fallback_replay"] is False,
         "paid actual-v=0 e/g guard and unchanged fixed F/G coefficients")

    rank_source=raw[RA_CHECK].decode("ascii")
    header="def polynomials(a,old,gamma,Mbase,F,G,e,g):"
    end="\n\ndef projection(a,old,Q,U,C):"
    need(rank_source.count(header)==1 and rank_source.count(end)==1,
         "immutable coefficient function boundary")
    body=rank_source.split(header,1)[1].split(end,1)[0]
    need(len(re.findall(r"\brho\b",body))==3 and body.count('a["RHO"]')==1
         and 'Z,O,rho=a["Z"],a["O"],a["RHO"]' in body
         and "L3=tuple(ps(A1,sc(A,rho)))" in body
         and "t=(neg(sc(g,rho)),g)" in body,
         "only the two outer-role coefficient expressions read adapted contact")
    rank={"__name__":"_immutable_polynomial_and_rank_functions_only","__file__":str(repo/BASE/RA_CHECK)}
    exec(compile(raw[RA_CHECK],rank["__file__"],"exec",dont_inherit=True),rank)
    need(all(rank["CAP"][k]==CAP[k] for k in ("dimension","max_row_shift","register_bits",
                                              "interval_ops","integer_divisions")),
         "unchanged audited rank protocol caps")
    old={"__name__":"_fixed_prefix_moment_ingress_only","__file__":str(repo/BASE/MO_CHECK)}
    exec(compile(raw[MO_CHECK],old["__file__"],"exec",dont_inherit=True),old)
    # Do not call the old rank ingress/main or point calculations.
    a,gamma,M=old["ingress"](repo,repo/BASE/MO_PROOF)
    need(a["NOPS"]<=27 and a["CT"]["divide"]==0 and len(M)==7
         and a["RHO"].lo==a["RHO"].hi==a["S"]//2,
         "unmodified H2 and literal prefix rho=1/2 at fixed moment ingress")
    a["CAP"]=dict(a["CAP"],interval_ops=CAP["interval_ops"],register_bits=CAP["register_bits"],
                  integer_divisions=CAP["integer_divisions"])
    a["CT"]["dyadic_row_scale"]=0

    def bank(k,n):
        arr=c["reverse_read"][k]
        need(len(arr)==n and all(len(y)==2 for y in arr),"fixed affine moment bank")
        return tuple(tuple(read(a,z) for z in y) for y in arr)

    F,G=bank("F",3),bank("G",2)
    e=tuple(read(a,v) for v in w["e_p0_p1"])
    g0=tuple(read(a,v) for v in w["g_p0_through_p2"])
    need(len(e)==2 and len(g0)==3,"new affine e and padded old g")
    mul,_,sub=old["poly"](a)
    g=tuple(x.meet(y) for x,y in zip(g0,sub(mul(F[0],G[1]),mul(F[1],G[0])),strict=True))
    return rank,old,a,gamma,M,F,G,e,g


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--repo",type=Path,required=True)
    ap.add_argument("--weighted-rank-proof",type=Path,required=True)
    args=ap.parse_args()
    rank,old,a,gamma,M,F,G,e,g=ingress(args.repo,args.weighted_rank_proof)
    # This is only the local outer-weight parameter of the pinned polynomial
    # function. Fixed H2 data were already read with literal RHO=1/2 above.
    outer_only=dict(a,RHO=a["Z"])
    Q,U,C,zero_slots=rank["polynomials"](outer_only,old,gamma,M,F,G,e,g)
    need(a["RHO"].lo==a["RHO"].hi==a["S"]//2 and outer_only["RHO"].zero(),
         "prefix literal rho unchanged; only outer weight specialized to zero")
    D,R=rank["projection"](a,old,Q,U,C)
    outcome=rank["full_rank"](a,rank["bezout"](a,D,R))
    if outcome["status"]=="CERTIFIED_FULL_RANK_EXCLUDES_REGULAR_UNPAID_H5":
        outcome["status"]="CERTIFIED_FULL_RANK_EXCLUDES_WEIGHTED_ZERO_TERMINAL_CHART"
    need(a["CT"]["divide"]==0 and a["NOPS"]<=CAP["interval_ops"],"one bounded matrix gate")
    out={
        "scope":"actual (v,r)=(0,1), only one scalar collision at weighted 0; normalized distinct-other regular chart",
        "not_claimed":"no other collision, no real root scan, no independent new nodal row, no unrestricted bound",
        "outer_contact":0,"prefix_literal_contact":[1,2],"additional_degree_ten_nodal_row_read":False,
        "degree_caps":{"Q0":[3,2],"U0":[3,2],"C0":[1,2],
                       "D_pr":7,"R_pr":8,"Bezout_dimension":8},
        "C0_structurally_zero_p_squared_slot_enclosures":zero_slots,
        "D_pr_ascending":[x.enc() for x in D],"R_pr_ascending":[x.enc() for x in R],
        "moment_scale":3600,"D_pr_scale":3600**9,"R_pr_scale":3600**12,
        "unrescaled_bezout_entry_scale":3600**21,"endpoint_scale":"2^-768",
        "rank_test":outcome,"inputs":PIN,"proof_sha256":PROOF,
        "checker_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
        "caps":CAP,"counts":a["CT"],"total_ops":a["NOPS"],"maximum_register_bits":a["PEAK"],
    }
    out_text=json.dumps(out,sort_keys=True,separators=(",",":"))
    need(len(out_text.encode("utf-8"))<=CAP["receipt_bytes"],"bounded weighted-zero matrix receipt")
    print(out_text)


if __name__=="__main__":
    main()
