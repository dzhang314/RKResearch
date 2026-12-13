#!/usr/bin/env python3
"""Held exact signed refinement of just the three ambiguous terminal-cardinal reads."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

BASE = "ai-generated/research/"
DIR = "erk12-live-terminal-rho-saturated-h5-positive-cover/"
RECEIPT = DIR+"receipt.json"
MANIFEST = DIR+"SHA256SUMS"
COVER = DIR+"check_saturated_h5_positive_cover.py"
COEFF_RECEIPT = "f7514a68ced1e1611e272fe0dd8729a8f4d20b8b28a9a520767b08f9e727ba0c"
PROOF = "27269b7c86dc93954ae66399236cca46f6feeeffa61a1d0c1a1192ef497f0ff6"
PIN = {
    RECEIPT:"cccc06696cbf5d8469422ac15499e723abcf1c17a3427f8b46ec423148df56c7",
    MANIFEST:"d7fa07d7c0d481972cac473be96585c3e69f701d354024ddd119437ca665a9a2",
    COVER:"5c847f73d3b4b1045342b4439e570d9e2c450f6f6b9f5a766fe6c4741c288785",
}
CELLS = ((118907486678872,48),(133580212436365,48),(140377370791864,48))
CAP = {"selected_roots":3,"starting_depth":48,"refined_depth":128,
       "direct_endpoint_bound":246,"interval_ops":9000,"integer_divisions":0,
       "rational_endpoint_conversions":6,"variable_stage_quotients":0,
       "register_bits":4096,"bytes_each":65536,"receipt_bytes":49152,
       "external_wall_seconds":12,"external_memory_mib":128}


def need(ok,why):
    if not ok:
        raise ArithmeticError(why)


def auth(path,sha):
    with path.open("rb") as f:
        raw = f.read(CAP["bytes_each"]+1)
    need(0<len(raw)<=CAP["bytes_each"] and sha256(raw).hexdigest()==sha,
         "pinned bytes: "+str(path))
    return raw


def ingress(repo,proof):
    auth(proof,PROOF)
    raw = {k:auth(repo/BASE/k,v) for k,v in PIN.items()}
    manifest = {name:h for h,name in
                (line.split() for line in raw[MANIFEST].decode("ascii").splitlines())}
    need(all(manifest[Path(k).name]==PIN[k] for k in (RECEIPT,COVER)),
         "accepted exact cover manifest pair")
    old = json.loads(raw[RECEIPT])
    need(old["checker_sha256"]==PIN[COVER]
         and old["coefficient_receipt_sha256"]==COEFF_RECEIPT
         and old["positive_cover"]["root_multiplicity_bounds"]==[5,5]
         and old["positive_cover"]["unresolved"]==0
         and old["global_projected_real_multiplicity_bounds"]==[5,5]
         and old["endpoint_scale"]=="2^-768" and old["total_ops"]==8204,
         "completed accepted five-root cover, not an input to new root counting")
    roots = [z for z in old["positive_cover"]["leaves"] if z["status"]=="ONE_SIMPLE_FINITE_ROOT"]
    need(len(roots)==5,"five accepted simple brackets")
    chosen = roots[1:4]
    need(tuple(tuple(z["refined"]["dyadic_cell"]) for z in chosen)==CELLS
         and all(z["shape_filter"]["status"]=="UNRESOLVED"
             and z["shape_filter"]["reason"]=="could not certify both terminal weights live"
             and z["shape_filter"]["terminal_cardinal_numerator_scale"]==27720
             for z in chosen)
         and all(roots[i]["shape_filter"]["status"]=="CERTIFIED_NECESSARY_REAL_SCALAR_PAIR"
                 for i in (0,4)),
         "only the three preserved terminal-liveness overlap cells")
    file = repo/BASE/COVER
    cov = {"__name__":"_archived_signed_evaluator_only","__file__":str(file)}
    exec(compile(raw[COVER],str(file),"exec",dont_inherit=True),cov)
    need(cov["PIN"][cov["RECEIPT"]]==COEFF_RECEIPT and cov["N"]==11
         and cov["PRIM_LCM"]==27720, "same archived polynomial and terminal scale")
    cov["CAP"] = dict(cov["CAP"],refine_depth=CAP["refined_depth"],
                      interval_ops=CAP["interval_ops"],register_bits=CAP["register_bits"],
                      rational_endpoint_conversions=CAP["rational_endpoint_conversions"])
    # Only reuse the accepted input checks, not positive_cover, main, or shape_filter.
    a,Z,sys,clocks = cov["ingress"](repo)
    return cov,a,Z,sys,clocks,chosen


def localized(cov,a,Z,node,ordinal,stats):
    result = {"positive_root_ordinal":ordinal}
    prior = node["refined"]
    j,d = prior["dyadic_cell"]
    result["prior_dyadic_cell"] = [j,d]
    sl,sr = prior["projective_endpoint_signs_in_t_order"]
    need(sl in (-1,1) and sr==-sl and d==CAP["starting_depth"],"old strict simple-bracket endpoints")

    def direct(j,d):
        stats["direct_endpoint_evaluations"] += 1
        need(stats["direct_endpoint_evaluations"]<=CAP["direct_endpoint_bound"],
             "bounded signed evaluations of only three existing brackets")
        return cov["direct_t"](a,Z,j,d)

    newleft,newright = direct(j,d).sign(),direct(j+1,d).sign()
    need(not newleft or newleft==sl,"left old endpoint sign consistent")
    need(not newright or newright==sr,"right old endpoint sign consistent")
    if not (newleft and newright):
        return dict(result,status="UNRESOLVED",reason="old endpoint sign not separated by direct read")
    reason = "REFINED_TO_BOUND"
    while d<CAP["refined_depth"]:
        mid = direct(2*j+1,d+1).sign()
        if not mid:
            reason = "MIDPOINT_UNSEPARATED_KEEP_EXISTING_BRACKET"
            break
        if mid==sl:
            j,sl = 2*j+1,mid
        else:
            j,sr = 2*j,mid
        d += 1
    box = cov["physical_edges"](j,d)
    need(all(x is not None for x in box) and sl==-sr,"strict finite refinements only")
    result.update({"refined_dyadic_cell":[j,d],"refined_p_rational_endpoints":box,
                   "endpoint_signs":[sl,sr],"refinement_status":reason})
    return result


def terminal(a,cov,sys,clocks,node,record):
    if "refined_p_rational_endpoints" not in record:
        return record
    Fp,Gp,Qp,Up = sys
    c10,c11,gamma = clocks
    old = node["shape_filter"]
    rd = lambda key:cov["read"](a,old[key])
    horner = lambda f,x:cov["horner"](a,f,x)
    p = cov["finite_p_box"](a,record["refined_p_rational_endpoints"]).meet(rd("p"))
    record["refined_p"] = p.enc()
    F0,F1,F2 = tuple(horner(x,p) for x in Fp)
    G0,G1 = tuple(horner(x,p) for x in Gp)
    q0,q1,q2 = tuple(horner(x,p) for x in Qp)
    u0,u1,u2 = tuple(horner(x,p) for x in Up)
    J = (q2*u1-u2*q1).meet(rd("common_linear_slope"))
    I = q2*u0-u2*q0
    if not (F0.sign() and J.sign()):
        return dict(record,status="UNRESOLVED",reason="F0 or common-linear slope not separately guarded")
    up = I.by(-1).meet(rd("u")*J)
    dn = (F1*J-F0*up).meet(rd("d")*J)
    if not dn.sign():
        return dict(record,status="UNRESOLVED",reason="genuine d boundary not separately guarded")
    Sn = (F2*J-F1*up).meet(rd("s")*dn)
    Wn = (G1*J-G0*up).meet(rd("w")*dn)

    jj,uj,uu = J*J,up*J,up*up
    q_at = q0*jj+q1*uj+q2*uu
    u_at = u0*jj+u1*uj+u2*uu
    need(not q_at.sign() and not u_at.sign(),"both exact zero homogeneous residues still enclosed")
    record["homogeneous_Q_U_zero_residue_enclosures"] = [q_at.enc(),u_at.enc()]
    scale = J*dn*dn
    if not scale.sign():
        return dict(record,status="UNRESOLVED",reason="projective cardinal scale not separated")
    need(scale.sign()==J.sign(),"positive square in the projective cardinal scale")

    fixed = (a["Z"],a["A0"],c10,c11,gamma,p)
    W9 = [a["O"]]
    for x in fixed:
        W9 = a["pmul"](W9,(x.by(-1),a["O"]))
    for factor in ((up.by(-1),J),(Sn.by(-1),dn),(Wn.by(-1),dn)):
        W9 = a["pmul"](W9,factor)
    need(len(W9)==10,"exact shared degree-nine projective cardinal product")
    M = cov["PRIM_LCM"]
    T0 = a["total"](x.by(M//(i+1)) for i,x in enumerate(W9))
    T1 = a["total"](x.by(M//(i+2)) for i,x in enumerate(W9))
    new = (T1-T0,T1-a["RHO"]*T0)
    old_nums = tuple(cov["read"](a,v) for v in old["terminal_cardinal_numerators_rho_one"])
    joined = [x.meet(scale*y) for x,y in zip(new,old_nums,strict=True)]

    # Parent intervals already certify distinctness. Read physical derivative
    # signs at the two literal terminals without dividing by their nodal gaps.
    sites = (a["Z"],a["A0"],c10,c11,gamma,rd("p"),rd("w"),rd("s"),rd("u"))
    signs = []
    for x,y in ((a["RHO"],a["O"]),(a["O"],a["RHO"])):
        sign = (x-y).sign()
        for v in sites:
            s = (x-v).sign()
            need(s!=0,"prior scalar distinctness at each actual terminal")
            sign *= s
        signs.append(sign)
    out = []
    for x,z,nd in zip(("rho","one"),joined,signs,strict=True):
        gsign = z.sign()*J.sign()
        status = ("SEPARATED_NONZERO" if gsign else
                  "EXACT_ZERO_POINT_ENCLOSURE" if z.zero() else "UNRESOLVED_ZERO_OVERLAP")
        out.append({"actual_terminal_clock":x,"status":status,"scaled_numerator":z.enc(),
                    "cardinal_numerator_sign_if_separated":gsign,
                    "nodal_derivative_sign":nd,
                    "actual_terminal_weight_sign_if_separated":gsign*nd})
    record["signed_nonzero_projective_multiplier_J_dn_squared"] = scale.enc()
    record["positive_integral_multiplier"] = M
    record["terminal_integral_signs"] = out
    if any(v["status"]=="EXACT_ZERO_POINT_ENCLOSURE" for v in out):
        record["status"] = "EXACT_DEAD_TERMINAL_NOT_IN_LIVE_BRANCH"
    elif all(v["status"]=="SEPARATED_NONZERO" for v in out):
        record["status"] = "BOTH_TERMINAL_WEIGHTS_LIVE_WITH_EXACT_SIGNS"
    else:
        record["status"] = "UNRESOLVED_TERMINAL_WEIGHT_OVERLAP"
    return record


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo",type=Path,required=True)
    ap.add_argument("--refinement-proof",type=Path,required=True)
    args = ap.parse_args()
    cov,a,Z,sys,clocks,chosen = ingress(args.repo,args.refinement_proof)
    stats = {"direct_endpoint_evaluations":0}
    reads = []
    for ordinal,node in enumerate(chosen,start=2):
        bracket = localized(cov,a,Z,node,ordinal,stats)
        reads.append(terminal(a,cov,sys,clocks,node,bracket))
    need(len(reads)==CAP["selected_roots"] and a["CT"]["divide"]==0
         and a["CT"]["rational_endpoint"]<=CAP["rational_endpoint_conversions"]
         and a["CT"]["interval_quotient"]==0, "three local reads only; zero variable stage quotients")
    out = {"status":"LOCAL_THREE_CARDINAL_REFINEMENTS",
           "scope":"three existing unresolved simple positive shapes in the live distinct (rho,1), h5-paid regular chart",
           "not_claimed":"no other bracket replay, root count, tableau, d=0, h5-unpaid or other collisions",
           "refined_shapes":reads,"prior_cover_receipt_sha256":PIN[RECEIPT],
           "coefficient_receipt_sha256":COEFF_RECEIPT,"endpoint_scale":"2^-768",
           "inputs":PIN,"inherited_cover_pins":cov["PIN"],"proof_sha256":PROOF,
           "checker_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
           "caps":CAP,"counts":a["CT"],"local_counts":stats,
           "total_ops":a["NOPS"],"maximum_register_bits":a["PEAK"]}
    data = json.dumps(out,sort_keys=True,separators=(",",":"))
    need(len(data.encode("utf-8"))<=CAP["receipt_bytes"],"bounded local receipt")
    print(data)


if __name__=="__main__":
    main()
