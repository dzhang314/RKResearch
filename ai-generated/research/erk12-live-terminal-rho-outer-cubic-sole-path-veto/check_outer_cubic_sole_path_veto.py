#!/usr/bin/env python3
"""Held fixed read of the original cubic-weight double-host veto on five scalar shapes."""
import argparse
from hashlib import sha256
import json
from math import comb
from pathlib import Path
import re

BASE = "ai-generated/research/"
COEFF_DIR = "erk12-live-terminal-rho-saturated-h5-coefficients/"
COVER_DIR = "erk12-live-terminal-rho-saturated-h5-positive-cover/"
REF_DIR = "erk12-live-terminal-rho-three-cardinal-refinements/"
MOM_DIR = "erk12-live-terminal-rho-regular-h5-projection/"
COEFF,COVER,REF = (d+"receipt.json" for d in (COEFF_DIR,COVER_DIR,REF_DIR))
MOM_CHECK = MOM_DIR+"check_regular_h5_projection.py"
MOM_PROOF = MOM_DIR+"written-regular-h5-projection.md"
COEFF_DRIVER = "1b53001dd4e11a0c929596f91c41bf3843e8a4f7ca01998f071e484ef08324bf"
COVER_DRIVER = "5c847f73d3b4b1045342b4439e570d9e2c450f6f6b9f5a766fe6c4741c288785"
REF_DRIVER = "fbbf80755b2600ca99cc44c1486999fc53237bb0f3b0c56175202590fca7af0c"
PROOF = "3ecbbd072bbf981b1fd55d21668af5bb7b1c27244a639bf7f1dec8cd613419fc"
PIN = {
    COEFF:"f7514a68ced1e1611e272fe0dd8729a8f4d20b8b28a9a520767b08f9e727ba0c",
    COEFF_DIR+"SHA256SUMS":"4afc4f83b3150db23f0524ca33cf5e90786ec374158ad8033beb30d663a39ac0",
    COVER:"cccc06696cbf5d8469422ac15499e723abcf1c17a3427f8b46ec423148df56c7",
    COVER_DIR+"SHA256SUMS":"d7fa07d7c0d481972cac473be96585c3e69f701d354024ddd119437ca665a9a2",
    REF:"f473c3d23d791d3c8ac9053b9c299fad2c7c13219326f342fe450408767e9c37",
    REF_DIR+"SHA256SUMS":"c9a5b30d2e701c8c5952cd863ac61c2f37d31305daaf52463e9105e3971191e5",
    MOM_CHECK:"1de0272c3f437016f702fbf1b7da23141f4bb8c6d09d2c1957195cc6e4835613",
    MOM_PROOF:"eccbeaed9c37d8aba245c6d38d0b19c0efdd710944ff2ee2b78a438535e8f07a",
}
OLD_CELLS = ((104473637118896,48),(118907486678872,48),(133580212436365,48),
             (140377370791864,48),(148311248961309,48))
NEW_CELLS = ((143750330791571374813403109296472920285,128),
             (161488567803928933894460116563483917216,128),
             (169705828039900960365479739924563693216,128))
CAP = {"cells":5,"bytes_each":65536,"receipt_bytes":32768,"interval_ops":1800,
       "integer_divisions":0,"register_bits":4096,
       "external_wall_seconds":8,"external_memory_mib":128}
HEX = re.compile(r"-?0x[0-9a-f]+\Z")
SIXTY_OVER = (0,60,30,20,15,12)


def need(ok,why):
    if not ok:
        raise ArithmeticError(why)


def auth(path,sha):
    with path.open("rb") as f:
        data = f.read(CAP["bytes_each"]+1)
    need(0<len(data)<=CAP["bytes_each"] and sha256(data).hexdigest()==sha,
         "pinned file: "+str(path))
    return data


def read(a,v):
    need(isinstance(v,list) and len(v)==2 and all(isinstance(x,str) and len(x)<=1027
         and HEX.fullmatch(x) for x in v), "archived outward dyadic interval")
    a["tick"]("read")
    return a["I"](*(int(x,16) for x in v))


def ingress(repo,proof):
    auth(proof,PROOF)
    raw = {k:auth(repo/BASE/k,v) for k,v in PIN.items()}
    for directory,path,name,driver in (
        (COEFF_DIR,COEFF,"check_saturated_h5_coefficients.py",COEFF_DRIVER),
        (COVER_DIR,COVER,"check_saturated_h5_positive_cover.py",COVER_DRIVER),
        (REF_DIR,REF,"check_three_local_cardinal_refinements.py",REF_DRIVER),
    ):
        manifest = {n:h for h,n in (line.split() for line in
                                    raw[directory+"SHA256SUMS"].decode("ascii").splitlines())}
        need(manifest["receipt.json"]==PIN[path] and manifest[name]==driver,
             "accepted local exact archive manifest")
    c,r,f = map(json.loads,(raw[COEFF],raw[COVER],raw[REF]))
    need(c["status"]=="SATURATED_H5_COEFFICIENT_ENCLOSURES"
         and c["checker_sha256"]==COEFF_DRIVER and c["Z_degree_exact_if_separated"]==11
         and c["moment_scale"]==3600 and c["reverse_read"]["u_system_scale"]==3600**3
         and r["checker_sha256"]==COVER_DRIVER and r["coefficient_receipt_sha256"]==PIN[COEFF]
         and r["positive_cover"]["root_multiplicity_bounds"]==[5,5]
         and r["positive_cover"]["unresolved"]==0
         and f["checker_sha256"]==REF_DRIVER and f["prior_cover_receipt_sha256"]==PIN[COVER]
         and f["coefficient_receipt_sha256"]==PIN[COEFF]
         and f["status"]=="LOCAL_THREE_CARDINAL_REFINEMENTS" and f["total_ops"]==7168
         and f["counts"]["interval_quotient"]==0
         and all(x["endpoint_scale"]=="2^-768" for x in (c,r,f)),
         "same accepted five roots, saturated system and local liveness refinements")
    roots = [x for x in r["positive_cover"]["leaves"] if x["status"]=="ONE_SIMPLE_FINITE_ROOT"]
    refined = f["refined_shapes"]
    need(tuple(tuple(x["refined"]["dyadic_cell"]) for x in roots)==OLD_CELLS
         and tuple(tuple(x["refined_dyadic_cell"]) for x in refined)==NEW_CELLS
         and tuple(x["positive_root_ordinal"] for x in refined)==(2,3,4)
         and all(roots[i]["shape_filter"]["status"]=="CERTIFIED_NECESSARY_REAL_SCALAR_PAIR"
                 for i in (0,4))
         and all(roots[i]["shape_filter"]["reason"]=="could not certify both terminal weights live"
                 for i in (1,2,3))
         and all(x["status"]=="BOTH_TERMINAL_WEIGHTS_LIVE_WITH_EXACT_SIGNS"
                 and all(z["actual_terminal_weight_sign_if_separated"]!=0 for z in x["terminal_integral_signs"])
                 for x in refined), "precisely the five live-terminal shape boxes")

    name = repo/BASE/MOM_CHECK
    mom = {"__name__":"_checked_moment_ingress_only","__file__":str(name)}
    exec(compile(raw[MOM_CHECK],str(name),"exec",dont_inherit=True),mom)
    a,gamma,Mbase = mom["ingress"](repo,repo/BASE/MOM_PROOF)
    need(a["NOPS"]<=27 and a["CT"]["divide"]==0,"only original old-moment ingress")
    a["CAP"] = dict(a["CAP"],interval_ops=CAP["interval_ops"],
                    integer_divisions=0,register_bits=CAP["register_bits"])

    def bank(k,n,m):
        raw = c["reverse_read"][k]
        need(len(raw)==n and all(len(x)==m for x in raw),"fixed saturated reverse read shape: "+k)
        return tuple(tuple(read(a,z) for z in x) for x in raw)

    banks = bank("F",3,2),bank("G",2,2),bank("Q_ascending_u_then_p",3,4),bank("U_ascending_u_then_p",3,4)
    return a,gamma,Mbase,banks,roots,{i:x for i,x in zip((2,3,4),refined,strict=True)}


def horner(a,f,x):
    z=f[-1]
    for c in reversed(f[:-1]):
        z=z*x+c
    return z


def scalar_moments(a,gamma,Mbase,p):
    m = tuple(Mbase[i+1]-p*Mbase[i] for i in range(6)) # 60 times the literal h3 moments
    one,rho = a["O"],a["RHO"]
    mid = one+gamma
    M = tuple((mid*m[i+1]-m[i+2]-gamma*m[i]).by(60) for i in range(3))

    def tp(k):
        return a["total"](m[i].by((-1 if i&1 else 1)*comb(k,i)) for i in range(k+1))

    T3,T4,T5 = (tp(k) for k in (3,4,5))
    G,V = one-gamma,one-rho
    centered = T5.by(3)-(G+V)*T4.by(5)+(G*V)*T3.by(10)
    b3 = one.by(-1)
    b2 = mid+rho
    b1 = (gamma+rho*mid).by(-1)
    b0 = rho*gamma
    J2 = tuple((m[0]-m[k+2]).by(SIXTY_OVER[k+2])
               -(m[1]-m[k+2]).by(SIXTY_OVER[k+1]) for k in range(4))
    powered = a["total"](x*y for x,y in zip((b0,b1,b2,b3),J2,strict=True))
    return M,centered.meet(powered),centered,powered


def candidate(a,gamma,Mbase,banks,old,ref,ordinal):
    sh = old["shape_filter"]
    rd = lambda k: read(a,sh[k])
    p = rd("p")
    if ref is not None:
        p = p.meet(read(a,ref["refined_p"]))
    cell = old["refined"]["dyadic_cell"] if ref is None else ref["refined_dyadic_cell"]
    out = {"positive_root_ordinal":ordinal,"unchanged_dyadic_cell":cell,"p":p.enc()}
    Fp,Gp,Qp,Up = banks
    F0,F1 = tuple(horner(a,x,p) for x in Fp[:2])
    G0,G1 = tuple(horner(a,x,p) for x in Gp)
    q0,q1,q2 = tuple(horner(a,x,p) for x in Qp)
    u0,u1,u2 = tuple(horner(a,x,p) for x in Up)
    J = (q2*u1-u2*q1).meet(rd("common_linear_slope"))
    un = (u2*q0-q2*u0)
    old_u,old_w = rd("u"),rd("w")
    un = un.meet(old_u*J)
    d0 = (F1-old_u*F0).meet(rd("d"))
    dn = (F1*J-F0*un).meet(d0*J)
    wn = (G1*J-G0*un).meet(old_w*dn)
    if not (F0.sign() and J.sign() and dn.sign() and d0.sign()):
        return dict(out,status="UNRESOLVED",reason="projective or genuine regular guard unseparated")
    need(dn.sign()==d0.sign()*J.sign(),"same regular clock branch")
    M,Xi,centered,powered = scalar_moments(a,gamma,Mbase,p)
    M0,M1,M2 = M
    L0n,L1n = M1*J-M0*un,M2*J-M1*un
    delta = F0*G1-F1*G0
    rho = a["RHO"]
    hom = (un-rho*J)*delta*dn+(dn*L1n-wn*L0n)*Xi

    # Direct older-clock route from the original plus-sign host wedge.
    L0,L1 = M1-old_u*M0,M2-old_u*M1
    Iu = G0-old_w*F0
    gs = old_w*L0-L1
    legacy = (old_u-rho)*Iu*d0+gs*Xi
    check = (legacy*d0*J*J).by(-1)
    match = hom.meet(check)
    return dict(out,
                status="SEPARATED_NONZERO_SCALAR_VETO" if match.sign()
                       else "UNRESOLVED_ZERO_OVERLAP",
                sign=match.sign(),scaled_necessary_veto=match.enc(),
                homogeneous_veto=hom.enc(),old_clock_read_of_negative_dJ2_times_wedge=check.enc(),
                Xi_from_centered_and_powered_moments=[centered.enc(),powered.enc()],
                regular_d_sign=d0.sign(),common_linear_slope_sign=J.sign())


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo",type=Path,required=True)
    ap.add_argument("--sole-path-proof",type=Path,required=True)
    args = ap.parse_args()
    a,gamma,M,banks,roots,refined = ingress(args.repo,args.sole_path_proof)
    data = [candidate(a,gamma,M,banks,node,refined.get(j),j) for j,node in enumerate(roots,1)]
    counts = {s:sum(x["status"]==s for x in data)
              for s in ("SEPARATED_NONZERO_SCALAR_VETO","UNRESOLVED_ZERO_OVERLAP","UNRESOLVED")}
    need(len(data)==CAP["cells"] and a["CT"]["divide"]==0 and a["NOPS"]<=CAP["interval_ops"],
         "exactly five unchanged root boxes, no interval division or refinement")
    payload = {"status":"ALL_FIVE_NECESSARY_SCALAR_SHAPES_VETOED"
                        if counts["SEPARATED_NONZERO_SCALAR_VETO"]==5
                        else "SOME_SHAPE_READS_UNRESOLVED",
               "scope":"live distinct (rho,1), h5-paid regular d!=0 scalar shapes in original fixed-prefix fold",
               "not_claimed":"no statement for d=0, h5-unpaid, other collisions or unrestricted ERK12",
               "results":data,"status_counts":counts,
               "veto_positive_scale_description":"3600^3 times squared scaled common-linear slope",
               "endpoint_scale":"2^-768","new_old_moments":0,"bracket_refinements":0,
               "inputs":PIN,"proof_sha256":PROOF,
               "checker_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
               "caps":CAP,"counts":a["CT"],"total_ops":a["NOPS"],"maximum_register_bits":a["PEAK"]}
    out=json.dumps(payload,sort_keys=True,separators=(",",":"))
    need(len(out.encode("utf-8"))<=CAP["receipt_bytes"],"bounded five-read receipt")
    print(out)


if __name__=="__main__":
    main()
