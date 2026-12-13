#!/usr/bin/env python3
"""Held padded coefficient determinant for the live terminal-rho d=0 branch."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

BASE = "ai-generated/research/"
CO = "erk12-live-terminal-rho-saturated-h5-coefficients/"
CONTACT = "erk12-live-terminal-rho-second-shift-reuse/README.md"
RECEIPT, MANIFEST = CO+"receipt.json",CO+"SHA256SUMS"
HELPER = "erk12-raw15-19-collision-and-second-host-wedge/check_raw15_19_wedge.py"
COEFF_CHECK = "1b53001dd4e11a0c929596f91c41bf3843e8a4f7ca01998f071e484ef08324bf"
COEFF_PROOF = "06280c84f0e2e7e0d472096a2dc749aed7fc17d257f1f1d4fb3af71ec9c8fdfd"
PROOF = "ea3831fe44e7a2e9a93ba05659ccb1990d5461da3c4325ad889bbdd030cb630a"
PIN = {
    RECEIPT:"f7514a68ced1e1611e272fe0dd8729a8f4d20b8b28a9a520767b08f9e727ba0c",
    MANIFEST:"4afc4f83b3150db23f0524ca33cf5e90786ec374158ad8033beb30d663a39ac0",
    CONTACT:"99383937466a13d3e44bdc35fa0bb602848aeb3ba1a1ad86acd15869d41d4f78",
    HELPER:"1a56a65555039cbb347e09ea3f87fd9657777632756a772cdde43a9462be6113",
}
CAP = {"bytes_each":65536,"receipt_bytes":8192,"interval_ops":192,"integer_divisions":0,
       "register_bits":4096,"external_wall_seconds":8,"external_memory_mib":128}
HEX = re.compile(r"-?0x[0-9a-f]+\Z")


def need(ok,why):
    if not ok:
        raise ArithmeticError(why)


def auth(path,sha):
    with path.open("rb") as f:
        raw=f.read(CAP["bytes_each"]+1)
    need(0<len(raw)<=CAP["bytes_each"] and sha256(raw).hexdigest()==sha,"pinned bytes: "+str(path))
    return raw


def ingress(repo,proof):
    auth(proof,PROOF)
    raw = {k:auth(repo/BASE/k,h) for k,h in PIN.items()}
    manifest = {name:h for h,name in (line.split() for line in raw[MANIFEST].decode("ascii").splitlines())}
    need(manifest["receipt.json"]==PIN[RECEIPT]
         and manifest["check_saturated_h5_coefficients.py"]==COEFF_CHECK
         and manifest["written-saturated-h5-eliminant.md"]==COEFF_PROOF,
         "same accepted affine F/G archive")
    old=json.loads(raw[RECEIPT])
    need(old["status"]=="SATURATED_H5_COEFFICIENT_ENCLOSURES"
         and old["checker_sha256"]==COEFF_CHECK and old["proof_sha256"]==COEFF_PROOF
         and old["endpoint_scale"]=="2^-768" and old["moment_scale"]==3600,
         "accepted moment scale and endpoint order")
    filename=repo/BASE/HELPER
    a={"__name__":"_accepted_dyadic_primitives_only","__file__":str(filename)}
    exec(compile(raw[HELPER],str(filename),"exec",dont_inherit=True),a)
    need(a["NOPS"]==0 and a["BITS"]==768 and not any(a["CT"].values()),
         "no old arithmetic called")
    a["CAP"]=dict(a["CAP"],interval_ops=CAP["interval_ops"],
                  integer_divisions=0,register_bits=CAP["register_bits"])

    def read(v):
        need(isinstance(v,list) and len(v)==2 and all(isinstance(x,str) and len(x)<=1027
             and HEX.fullmatch(x) for x in v),"outward interval endpoint shape")
        a["tick"]("read")
        return a["I"](*(int(x,16) for x in v))

    def bank(key,n):
        q=old["reverse_read"][key]
        need(len(q)==n and all(len(t)==2 for t in q),"actual affine padded moment bank")
        return tuple(tuple(read(x) for x in v) for v in q)

    return a,bank("F",3),bank("G",2)


def four_row(a,f,g):
    Z,O = a["Z"],a["O"]
    f0,f1,f2=f
    g0,g1,g2=g
    rows=((f2,f1,f0,Z),(Z,f2,f1,f0),(g2,g1,g0,Z),(Z,g2,g1,g0))
    partial={0:O}
    for row in rows:
        following={}
        for mask,value in partial.items():
            if value.zero():
                continue
            for i,x in enumerate(row):
                j=1<<i
                if mask&j or x.zero():
                    continue
                slot=mask|j
                term=value*x
                prev=following.get(slot,Z)
                following[slot]=prev-term if (mask>>(i+1)).bit_count()&1 else prev+term
        partial=following
    return partial.get(15,Z)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--repo",type=Path,required=True)
    ap.add_argument("--singular-proof",type=Path,required=True)
    args=ap.parse_args()
    a,F,G=ingress(args.repo,args.singular_proof)
    f0,f1,f2=F
    g0,g1=G
    mul=a["pmul"]
    f=tuple(x-y for x,y in zip(mul(f0,f2),mul(f1,f1),strict=True))
    g=tuple(x-y for x,y in zip(mul(f0,g1),mul(f1,g0),strict=True))
    need(len(f)==len(g)==3,"two padded quadratic widths")
    p,q,r=f
    h,i,j=g
    B=r*h-p*j
    C=r*i-q*j
    A=q*h-p*i
    bez=B*B-C*A
    det=four_row(a,f,g)
    pair=det.meet(bez)
    f_zero,g_zero=all(x.zero() for x in f),all(x.zero() for x in g)
    if f_zero or g_zero:
        status="EXACT_ZERO_POLYNOMIAL_NO_FINITE_ROOT_INFERENCE"
    elif pair.zero():
        status="EXACT_ZERO_RESULTANT_NO_FINITE_ROOT_INFERENCE"
    elif det.sign()!=0 and bez.sign()==det.sign():
        status="SEPARATED_RESULTANT_EXCLUDES_SINGULAR_D0"
    else:
        status="UNRESOLVED_RESULTANT_SIGN"
    need(a["CT"]["divide"]==0 and a["NOPS"]<=CAP["interval_ops"],"bounded signed read")
    out={"status":status,
         "scope":"distinct normalized live (rho,1), d=0 across physical adjoint channels",
         "not_claimed":"no result on d!=0 or any chart not satisfying the fixed-prefix guards",
         "endpoint_scale":"2^-768","determinant_scale":3600**8,
         "f_p0_through_p2":[x.enc() for x in f],"g_p0_through_p2":[x.enc() for x in g],
         "f_exactly_zero_from_point_slots":f_zero,"g_exactly_zero_from_point_slots":g_zero,
         "padded_sylvester":det.enc(),"two_quadratic_formula":bez.enc(),
         "matched_determinant":pair.enc(),"sylvester_sign":det.sign(),"comparison_sign":bez.sign(),
         "inputs":PIN,"proof_sha256":PROOF,
         "checker_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
         "caps":CAP,"counts":a["CT"],"total_ops":a["NOPS"],"maximum_register_bits":a["PEAK"]}
    raw=json.dumps(out,sort_keys=True,separators=(",",":"))
    need(len(raw.encode("utf-8"))<=CAP["receipt_bytes"],"bounded singular test receipt")
    print(raw)


if __name__=="__main__":
    main()
