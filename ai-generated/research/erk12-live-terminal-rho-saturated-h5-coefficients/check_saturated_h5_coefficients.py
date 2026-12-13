#!/usr/bin/env python3
"""Held coefficient evaluator for the saturated live-rho h5-paid eliminant."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

BASE = "ai-generated/research/"
PRIOR = "erk12-live-terminal-rho-regular-h5-projection/"
P_RECEIPT = PRIOR + "receipt.json"
P_CHECK = PRIOR + "check_regular_h5_projection.py"
P_PROOF = PRIOR + "written-regular-h5-projection.md"
P_MANIFEST = PRIOR + "SHA256SUMS"
PROOF = "06280c84f0e2e7e0d472096a2dc749aed7fc17d257f1f1d4fb3af71ec9c8fdfd"
PIN = {
    P_RECEIPT:"ff0de3234bd1f16a5de9f668b0fd4664f82f4e84f8ec9abfa4e962e21f0b7fab",
    P_CHECK:"1de0272c3f437016f702fbf1b7da23141f4bb8c6d09d2c1957195cc6e4835613",
    P_PROOF:"eccbeaed9c37d8aba245c6d38d0b19c0efdd710944ff2ee2b78a438535e8f07a",
    P_MANIFEST:"ff0d3d0619fd45a8ab80d5434a4ade8fc676e07f4a63b77298ec829e5611bac5",
}
CAP = {"bytes_each":65536,"receipt_bytes":49152,"interval_ops":4800,
       "integer_divisions":0,"register_bits":4096,
       "external_wall_seconds":8,"external_memory_mib":128}
HEX = re.compile(r"-?0x[0-9a-f]+\Z")


def need(x, why):
    if not x:
        raise ArithmeticError(why)


def auth(path, sha):
    with path.open("rb") as f:
        raw = f.read(CAP["bytes_each"] + 1)
    need(0 < len(raw) <= CAP["bytes_each"] and sha256(raw).hexdigest() == sha,
         "pinned bytes: " + str(path))
    return raw


def old_ingress(repo, proof):
    auth(proof, PROOF)
    raw = {k:auth(repo / BASE / k, v) for k, v in PIN.items()}
    manifest = {name:h for h,name in
                (line.split() for line in raw[P_MANIFEST].decode("ascii").splitlines())}
    need(all(manifest[Path(k).name] == PIN[k] for k in (P_RECEIPT,P_CHECK,P_PROOF)),
         "canonical bounded projection manifest")
    receipt = json.loads(raw[P_RECEIPT])
    first = receipt["finite_p_gate"]
    fiber = receipt["optional_fiber_gate"]
    need(receipt["checker_sha256"] == PIN[P_CHECK] and receipt["proof_sha256"] == PIN[P_PROOF]
         and receipt["endpoint_scale"] == "2^-768" and receipt["point_resultant_scale"] == 3600**15
         and receipt["total_ops"] == 699 and receipt["counts"]["divide"] == 0
         and first["status"] == "CERTIFIED_BOUNDED_P_PROJECTION"
         and first["formal_specialization_p"] == 0 and first["padded_determinant_sign"] == 1
         and first["pseudo_remainder_norm_sign"] == 1 and first["formal_q2_sign"] != 0
         and fiber["status"] == "CERTIFIED_NO_IDENTICALLY_ZERO_Q_FIBER"
         and fiber["padded_fiber_sign"] == 1,
         "previous point nonidentity and no-zero-fiber exact receipts only")
    filename = repo / BASE / P_CHECK
    old = {"__name__":"_accepted_moment_reader_only","__file__":str(filename)}
    exec(compile(raw[P_CHECK],str(filename),"exec",dont_inherit=True), old)
    need(receipt["inputs"] == old["PIN"], "same held checker and its six source pins")
    # This reads only authenticated fixed old moment data and their existing recurrence.
    # Never call the earlier point_nonidentity, fiber_guard, or main.
    a, gamma, M = old["ingress"](repo, repo / BASE / P_PROOF)
    need(a["NOPS"] <= 27 and a["CT"]["divide"] == 0, "ingress-only operation ledger")
    a["CAP"] = dict(a["CAP"],interval_ops=CAP["interval_ops"],
                    integer_divisions=CAP["integer_divisions"],register_bits=CAP["register_bits"])
    return a, old, gamma, M, first["padded_determinant_p0"]


def read(a, v):
    need(isinstance(v,list) and len(v)==2 and all(isinstance(x,str) and len(x)<=1027
         and HEX.fullmatch(x) for x in v), "exact archived anchor interval")
    a["tick"]("read")
    return a["I"](*(int(x,16) for x in v))


def calculate(a, old, gamma, M):
    ZI = a["Z"]
    f0,g0,h0,m0 = old["components"](a,gamma,M[1:],True)
    f1,g1,h1,m1 = old["components"](a,gamma,tuple(x.by(-1) for x in M[:-1]),True)
    F = tuple(tuple(t) for t in zip(f0,f1,strict=True))
    G = tuple(tuple(t) for t in zip(g0,g1,strict=True))
    H = (h0,h1)
    Mv = tuple(tuple(t) for t in zip(m0,m1,strict=True))
    A,A1,A2 = F
    B0,B1 = G
    pm,pa,ps = old["poly"](a)

    def sc(f,k):
        return tuple(x.by(k) for x in f)

    def ua(f,g,minus=False):
        n = max(len(f),len(g))
        x,y = list(f)+[(ZI,)]*(n-len(f)), list(g)+[(ZI,)]*(n-len(g))
        return tuple(tuple((ps if minus else pa)(i,j)) for i,j in zip(x,y,strict=True))

    def us(f,g):
        return ua(f,g,True)

    def um(f,g):
        out = [(ZI,)]*(len(f)+len(g)-1)
        for i,x in enumerate(f):
            for j,y in enumerate(g):
                out[i+j] = tuple(pa(out[i+j],pm(x,y)))
        return tuple(out)

    def uz(f,g):
        need(1<=len(f)<=3 and 1<=len(g)<=3, "padded quadratic Bezout inputs")
        f0,f1,f2 = list(f)+[(ZI,)]*(3-len(f))
        g0,g1,g2 = list(g)+[(ZI,)]*(3-len(g))
        return (ps(pm(f1,g0),pm(f0,g1)), ps(pm(f2,g0),pm(f0,g2)),
                ps(pm(f2,g1),pm(f1,g2)))

    d,s,w = (A1,sc(A,-1)),(A2,sc(A1,-1)),(B1,sc(B0,-1))
    L0,L1,L2 = tuple((Mv[i+1],sc(Mv[i],-1)) for i in range(3))
    Lambda = ua(s,w)
    V = us(um(d,(H,)),um(Lambda,(B0,)))
    J2 = us(um(d,L2),um(Lambda,L1))
    dV, SW, negL0V = um(d,V), um(s,w), tuple(sc(q,-1) for q in um(L0,V))
    Q = ua(dV,um((A,),SW))
    U = ua(um((A,),J2),negL0V)
    E0,Ef,Ez = uz(dV,J2),uz(SW,negL0V),uz(SW,J2)
    E00,E01,E11 = tuple(pa(pa(x,y),pm(A,z)) for x,y,z in zip(E0,Ef,Ez,strict=True))
    V0,V1 = V
    lam = ps(pm(A,Mv[1]),pm(A1,Mv[0]))
    trace_inner = pa(ps(pm(pm(V1,V1),E00),sc(pm(pm(V0,V1),E01),2)),
                     pm(pm(V0,V0),E11))
    detE = ps(pm(E00,E11),pm(E01,E01))
    Z = sc(pa(pm(lam,trace_inner),pm(A,detE)),-1)
    need(len(Z)==12 and len(Q)==len(U)==3 and all(len(z)==4 for z in (*Q,*U)),
         "actual exact padded length bounds, no coefficient truncation")

    # Alternate formula from the two direct quadratics, not from the rank read.
    q0,q1,q2 = Q
    u0,u1,u2 = U
    Ii = ps(pm(q2,u0),pm(q0,u2))
    Jj = ps(pm(q2,u1),pm(q1,u2))
    Kk = ps(pm(q1,u0),pm(q0,u1))
    R2 = ps(pm(Ii,Ii),pm(Jj,Kk))
    AZ = pm(A,Z)
    need(len(R2)==len(AZ)==13, "padded equality through degree twelve")
    joined = tuple(x.meet(y) for x,y in zip(AZ,R2,strict=True))
    f = ps(pm(A,A2),pm(A1,A1))
    g = ps(pm(A,B1),pm(A1,B0))
    return Z,F,G,U,Q,f[0],g[0],joined


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path, required=True)
    ap.add_argument("--saturated-proof", type=Path, required=True)
    args = ap.parse_args()
    a,old,gamma,M,anchor_data = old_ingress(args.repo,args.saturated_proof)
    Z,F,G,U,Q,f0,g0,joined = calculate(a,old,gamma,M)
    archived = read(a,anchor_data)
    actual = f0*g0*Z[0]
    anchor = actual.meet(archived)
    need(archived.sign()==1 and anchor.sign()==1 and a["CT"]["divide"]==0,
         "same exact old positive point by the proved factorization")
    distinguished = [[z.enc() for z in col] for col in F]
    out = {
        "status":"SATURATED_H5_COEFFICIENT_ENCLOSURES",
        "scope":"live distinct (rho,1), d!=0, h5-paid necessary scalar projection only",
        "not_claimed":"no root count, physical candidate, h5-unpaid or d=0 result, or tableau",
        "endpoint_scale":"2^-768","moment_scale":3600,"Z_scale":3600**11,
        "padded_Z_degree_bound":11,"Z_ascending_p":[x.enc() for x in Z],
        "Z_degree_exact_if_separated":11 if Z[-1].sign() else None,
        "Z_coefficient_signs":[x.sign() for x in Z],
        "Z0_nonzero_from_accepted_point":True,
        "f0":f0.enc(),"g0":g0.enc(),"factor_product_old_positive_anchor":anchor.enc(),
        "direct_padded_AZ_vs_resultant_slot_matches":len(joined),
        "reverse_read":{"F":distinguished,"G":[[z.enc() for z in col] for col in G],
                        "u_system_scale":3600**3,
                        "Q_ascending_u_then_p":[[z.enc() for z in col] for col in Q],
                        "U_ascending_u_then_p":[[z.enc() for z in col] for col in U]},
        "num_new_old_moments":0,"prior_arithmetic_recomputed":False,
        "inputs":PIN,"inherited_source_pins":old["PIN"],"proof_sha256":PROOF,
        "checker_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
        "caps":CAP,"counts":a["CT"],"total_ops":a["NOPS"],"maximum_register_bits":a["PEAK"],
    }
    result = json.dumps(out,sort_keys=True,separators=(",",":"))
    need(len(result.encode("utf-8"))<=CAP["receipt_bytes"],"bounded coefficient receipt")
    print(result)


if __name__ == "__main__":
    main()
