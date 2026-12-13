#!/usr/bin/env python3
"""Held affine/quadratic guard for the single actual weighted-zero terminal collision."""
import argparse
from hashlib import sha256
import json
from math import comb
from pathlib import Path
import re

BASE="ai-generated/research/"
SG="erk12-live-terminal-rho-singular-d0/"
MAP="erk12-fixed-prefix-distinct-scope-map-and-dead-rho/README.md"
CUT="erk12-live-terminal-rho-unpaid-h5-two-cubic-hosts/written-unpaid-h5-two-cubic-hosts.md"
MO="erk12-live-terminal-rho-regular-h5-projection/"
SG_RECEIPT,SG_MAN=SG+"receipt.json",SG+"SHA256SUMS"
MO_CHECK,MO_PROOF=MO+"check_regular_h5_projection.py",MO+"written-regular-h5-projection.md"
SG_CHECK="513c9a42011fdc9aec1763d8a4fac18aa4acfcd9e6646a16bbd82a2cf3e660ac"
PROOF="28814b8b6609587e202d49bc3d0aa6e8c12aa47b095bc2042e6cb94430cb2c4c"
PIN={
    SG_RECEIPT:"5455c544ac86287ee5893a80b43144bfd8600b299deb9ea515329fda0b0b0f98",
    SG_MAN:"c92241b89bbe6b538fa40696812b9d8058bc7162dc5965f7392c64d04518f63f",
    MAP:"54389a4d07fbcae518eaa422a827ab6ddc61b9c29884c7e18f47edbd81ad77b4",
    CUT:"c67589da2763d6f1e587966d957a2a0f2dc2ab6b50a406192e2b48733a06062c",
    MO_CHECK:"1de0272c3f437016f702fbf1b7da23141f4bb8c6d09d2c1957195cc6e4835613",
    MO_PROOF:"eccbeaed9c37d8aba245c6d38d0b19c0efdd710944ff2ee2b78a438535e8f07a",
}
CAP={"bytes_each":65536,"receipt_bytes":8192,"interval_ops":256,"integer_divisions":0,
     "register_bits":4096,"external_wall_seconds":8,"external_memory_mib":128}
HEX=re.compile(r"-?0x[0-9a-f]+\Z")
SIXTY_OVER=(0,60,30,20,15,12)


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
         and HEX.fullmatch(x) for x in v),"exact dyadic coefficient enclosure")
    a["tick"]("read")
    return a["I"](*(int(x,16) for x in v))


def ingress(repo,proof):
    auth(proof,PROOF)
    raw={k:auth(repo/BASE/k,h) for k,h in PIN.items()}
    manifest={name:h for h,name in
              (z.split() for z in raw[SG_MAN].decode("ascii").splitlines())}
    need(manifest["receipt.json"]==PIN[SG_RECEIPT]
         and manifest["check_terminal_rho_singular_d0.py"]==SG_CHECK,
         "accepted same normalized d=0 coefficient determinant")
    sg=json.loads(raw[SG_RECEIPT])
    need(sg["status"]=="SEPARATED_RESULTANT_EXCLUDES_SINGULAR_D0"
         and sg["checker_sha256"]==SG_CHECK and sg["endpoint_scale"]=="2^-768"
         and sg["determinant_scale"]==3600**8 and sg["total_ops"]==105
         and sg["counts"]["divide"]==0 and sg["sylvester_sign"]==sg["comparison_sign"]==1
         and len(sg["g_p0_through_p2"])==3,"unchanged exact g polynomial")
    filename=repo/BASE/MO_CHECK
    prior={"__name__":"_old_moment_inputs_only","__file__":str(filename)}
    exec(compile(raw[MO_CHECK],str(filename),"exec",dont_inherit=True),prior)
    a,gamma,Mbase=prior["ingress"](repo,repo/BASE/MO_PROOF)
    need(a["NOPS"]<=27 and a["CT"]["divide"]==0,"old fixed moment ingress only")
    a["CAP"]=dict(a["CAP"],interval_ops=CAP["interval_ops"],integer_divisions=0,
                  register_bits=CAP["register_bits"])
    g=tuple(read(a,t) for t in sg["g_p0_through_p2"])
    return a,gamma,Mbase,g


def omega_zero_read(a,gamma,m):
    # The six entries m are 60-scaled moments of one affine coefficient of h3.
    one=a["O"]
    G=one-gamma

    def t(k):
        return a["total"](m[j].by((-1 if j&1 else 1)*comb(k,j)) for j in range(k+1))

    t3,t4,t5=(t(k) for k in (3,4,5))
    v1=t5.by(3)-(one+G)*t4.by(5)+G*t3.by(10)

    def J2(k):
        return (m[0]-m[k+2]).by(SIXTY_OVER[k+2])-(m[1]-m[k+2]).by(SIXTY_OVER[k+1])

    v2=(one+gamma)*J2(2)-J2(3)-gamma*J2(1)
    return v1.meet(v2),(v1,v2)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--repo",type=Path,required=True)
    ap.add_argument("--weighted-zero-proof",type=Path,required=True)
    args=ap.parse_args()
    a,gamma,M,g=ingress(args.repo,args.weighted_zero_proof)
    e0,first=omega_zero_read(a,gamma,M[1:])
    e1,second=omega_zero_read(a,gamma,tuple(x.by(-1) for x in M[:-1]))
    g0,g1,g2=g
    # Conventional padded determinant of (e1*p+e0, g2*p^2+g1*p+g0).
    explicit=e1*e1*g0-e0*e1*g1+e0*e0*g2
    minors=e1*(e1*g0-e0*g1)+e0*(e0*g2)
    overlap=explicit.meet(minors)
    ok=explicit.sign()!=0 and explicit.sign()==minors.sign()
    need(a["CT"]["divide"]==0 and a["NOPS"]<=CAP["interval_ops"],"bounded weighted-zero coefficient read")
    out={
        "status":"NONZERO_WEIGHTED_ZERO_E_G_GUARD" if ok else "UNRESOLVED_WEIGHTED_ZERO_E_G_GUARD",
        "scope":"only one scalar collision at actual raw18=0 and raw19=1, eleven labels on ten sites",
        "not_claimed":"no scalar root or tableau exclusion beyond the guarded exceptions; no a collision",
        "e_p0_p1":[e0.enc(),e1.enc()],"g_p0_through_p2":[x.enc() for x in g],
        "two_e_form_reads":[[x.enc() for x in z] for z in (first,second)],
        "padded_determinant":overlap.enc(),"signed_forms":[explicit.enc(),minors.enc()],
        "guard_sign_if_certified":overlap.sign() if ok else None,
        "determinant_scale":3600**4,"endpoint_scale":"2^-768",
        "num_extra_moments":0,"candidate_or_nodal_fallback_replay":False,
        "inputs":PIN,"proof_sha256":PROOF,
        "checker_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
        "caps":CAP,"counts":a["CT"],"total_ops":a["NOPS"],"maximum_register_bits":a["PEAK"],
    }
    out=json.dumps(out,sort_keys=True,separators=(",",":"))
    need(len(out.encode("utf-8"))<=CAP["receipt_bytes"],"bounded weighted-zero receipt")
    print(out)


if __name__=="__main__":
    main()
