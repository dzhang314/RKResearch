#!/usr/bin/env python3
"""Held p-bracket sign for the distinct clock-one H2 shifted mask."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

BASE = "ai-generated/research/"
OLD = "erk12-size6-release-fixed-fold/receipt.json"
H3 = "erk12-late-three-clock-rank-determinant/receipt.json"
M0 = "erk12-movable-raw12-h3-affine-pencil/receipt.json"
HELPER = "erk12-raw15-19-collision-and-second-host-wedge/check_raw15_19_wedge.py"
ROOT = "erk12-moving-raw13-distinct-clock-one-shifted-cubic/"
RECEIPT = ROOT + "receipt.json"
MANIFEST = ROOT + "SHA256SUMS"
ROOT_PROOF = ROOT + "written-distinct-clock-one.md"
ROOT_CHECKER = "d7d8b079c3e24089c9824ab1c19340dfb8340a14ef3bc6b4616ce177bac88c7f"
PROOF = "719116b5fa98507abc0bbf8d576c2aa1ff510024920c35cd25683183980b8b2a"
PIN = {
    OLD:"d60acd30aa1b74824dc347da7148cef2eb1e9ba713874ff9c87bfd6f6e09eeb6",
    H3:"b41591110f3fb590bfba4e4f182ba8bdf7fe2d13eab3869f9406c66656b08d64",
    M0:"0e282ba221af904ef46dc0ed7ad688dd0dec7264ee84162618cab5a081b844f7",
    HELPER:"1a56a65555039cbb347e09ea3f87fd9657777632756a772cdde43a9462be6113",
    RECEIPT:"86fcd2179af5d02cf2c2773d8d9ea1c4e81186fa21bd0ac0e1241e482fd5d39c",
    MANIFEST:"54f747488440d08bb8f21059252c6129c144f10c076ec083d28673d07be52642",
    ROOT_PROOF:"4eec574e84c634632912c623cd375c3dce04e1acaa55b26becc063b6f1362e99",
}
CAP = {"bytes_each":65536,"receipt_bytes":16384,"interval_ops":512,
       "integer_divisions":0,"register_bits":4096,
       "external_wall_seconds":8,"external_memory_mib":128}
REPS=(10,11,12,13,14,15,16,18,19)


def need(ok,label):
    if not ok:
        raise ArithmeticError(label)


def auth(path,digest):
    with path.open("rb") as f:
        raw=f.read(CAP["bytes_each"]+1)
    need(0<len(raw)<=CAP["bytes_each"] and sha256(raw).hexdigest()==digest,
         "pinned file: "+str(path))
    return raw


def ingress(repo, proof):
    auth(proof,PROOF)
    raw={key:auth(repo / BASE / key,v) for key,v in PIN.items()}
    manifest=dict(tuple(reversed(line.split())) for line in raw[MANIFEST].decode("ascii").splitlines())
    need(manifest["receipt.json"]==PIN[RECEIPT]
         and manifest["written-distinct-clock-one.md"]==PIN[ROOT_PROOF]
         and manifest["check_distinct_clock_one_crossed_cubic.py"]==ROOT_CHECKER,
         "accepted exact isolated-root archive manifest")
    old,h3,base,roots=map(json.loads,(raw[OLD],raw[H3],raw[M0],raw[RECEIPT]))
    need(old["endpoint_format"]=="hex endpoints, scaled by 2^-768"
         and old["repeated_group"]==16 and tuple(z["rep"] for z in old["scalar_groups"])==REPS,
         "fixed forward chart and old scalar labels")
    need(roots["status"]=="CERTIFIED_COMPLETE_SIMPLE_REAL_ROOT_BRACKETS"
         and roots["exact_real_root_count"]==1 and len(roots["isolated_early_shapes"])==1
         and roots["unresolved_root_brackets"]==[]
         and roots["proof_sha256"]==PIN[ROOT_PROOF] and roots["checker_sha256"]==ROOT_CHECKER
         and roots["endpoint_scale"]=="2^-768"
         and roots["inputs"][OLD]==PIN[OLD] and roots["inputs"][H3]==PIN[H3]
         and roots["inputs"][M0]==PIN[M0]
         and roots["isolated_early_shapes"][0]["status"]=="REGULAR_EARLY_SCALAR_CANDIDATE_ONLY",
         "one complete, simple, guarded root bracket only")
    need(base["status"]=="NONZERO_MOVABLE_RAW12_H3_PENCIL"
         and base["base_moment_scale"]==60 and base["endpoint_scale"]=="2^-768"
         and h3["status"]=="NONZERO_COMMON_AFFINE_DETERMINANT" and h3["endpoint_scale"]=="2^-768"
         and base["inputs"][H3]==PIN[H3] and base["inputs"][OLD]==PIN[OLD],
         "authentic earlier H2 base moment and h3 array")
    filename=repo / BASE / HELPER
    p={"__name__":"_outward_primitives_only","__file__":str(filename)}
    exec(compile(raw[HELPER],str(filename),"exec",dont_inherit=True),p)
    need(p["NOPS"]==0 and p["BITS"]==768,"helper main not called")
    p["CAP"]=dict(p["CAP"],interval_ops=CAP["interval_ops"],
                  integer_divisions=CAP["integer_divisions"],register_bits=CAP["register_bits"])
    read=p["read"]
    p_old=read(old["scalar_groups"][2]["clock"])
    gamma=read(old["scalar_groups"][6]["clock"])
    p_star=read(roots["isolated_early_shapes"][0]["p"])
    need(0 < p_star.hi-p_star.lo <= p["S"]>>96,"untampered single p bracket resolution")
    M=[read(base["base_moment_M0"])]
    h=tuple(map(read,h3["joined_m0_to_m5"]))
    need(len(h)==6,"six paid old h3 moments")
    for z in h:
        M.append(z.by(60)+p_old*M[-1])
    return p,p_star,gamma,M


def det3(cols):
    (a,b,c),(d,e,f),(g,h,i)=cols
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def det3_expanded(cols):
    (a,b,c),(d,e,f),(g,h,i)=cols
    return (a*e*i+b*f*g+c*d*h)-(c*e*g+b*d*i+a*f*h)


def values(p,z,gamma,M):
    # 60 M_j are archived/reconstructed, so the first column carries scale 3600.
    u=tuple((M[0]-M[j+1]).by(60//(j+1)) for j in range(5))
    w=p["O"]+gamma
    a=tuple(w*u[i+1]-u[i+2]-gamma*u[i] for i in range(3))
    m=tuple(M[i+1]-z*M[i] for i in range(6))
    b=tuple(w*m[i+1]-m[i+2]-gamma*m[i] for i in range(4))
    direct=det3((a,b[:3],b[1:]))

    # Independent grouping via consecutive differences of unshifted columns.
    v=tuple((M[0]-M[i+2]).by(60//(i+2))
            -gamma*(M[0]-M[i+1]).by(60//(i+1)) for i in range(4))
    alt_a=tuple(v[i]-v[i+1] for i in range(3))

    def weighted_difference(mom):
        n=tuple(mom[i+1]-gamma*mom[i] for i in range(5))
        return tuple(n[i]-n[i+1] for i in range(4))

    c0=weighted_difference(M[1:])
    c1=weighted_difference(M[:-1])
    b_check=tuple(q.meet(y-z*t) for q,y,t in zip(b,c0,c1,strict=True))
    a_check=tuple(x.meet(y) for x,y in zip(a,alt_a,strict=True))
    q0=det3_expanded((alt_a,c0[:3],c0[1:]))
    q1=(det3_expanded((alt_a,c1[:3],c0[1:]))+det3_expanded((alt_a,c0[:3],c1[1:]))).by(-1)
    q2=det3_expanded((alt_a,c1[:3],c1[1:]))
    polynomial=q0+z*(q1+z*q2)
    return direct.meet(polynomial), (direct,polynomial), (q0,q1,q2), a_check,b_check


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--repo",type=Path,required=True)
    parser.add_argument("--h2-shifted-proof",type=Path,required=True)
    args=parser.parse_args()
    p,z,gamma,M=ingress(args.repo,args.h2_shifted_proof)
    ans,reads,coeff,a,b=values(p,z,gamma,M)
    need(p["CT"]["divide"]==0 and p["NOPS"]<=CAP["interval_ops"],
         "bounded zero-rational-division p-only quadratic ledger")
    out={"status":"NONZERO_H2_AT_SOLE_CLOCK_ONE_P" if ans.sign() else "SIGN_UNSEPARATED_NO_EXCLUSION",
         "scope":"distinct off-contact raw13-moving clock-one chart with live raw18 and truthful size-five ingress",
         "not_claimed":"no statements for collisions, contacts, dead raw18, or unrestricted ERK12",
         "endpoint_scale":"2^-768","determinant_scale":60**4,
         "p_bracket":z.enc(),"determinant":ans.enc(),"sign":ans.sign(),
         "independent_determinants":[x.enc() for x in reads],
         "quadratic_coefficients_ascending":[x.enc() for x in coeff],
         "matched_first_column":[x.enc() for x in a],
         "matched_consecutive_other_columns":[x.enc() for x in b],
         "inputs":PIN,"proof_sha256":PROOF,
         "checker_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
         "caps":CAP,"counts":p["CT"],"total_ops":p["NOPS"],"maximum_register_bits":p["PEAK"]}
    output=json.dumps(out,sort_keys=True,separators=(",",":"))
    need(len(output.encode("utf-8"))<=CAP["receipt_bytes"],"only a bounded receipt")
    print(output)


if __name__=="__main__":
    main()
