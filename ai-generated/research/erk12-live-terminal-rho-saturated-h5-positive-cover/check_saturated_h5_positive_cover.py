#!/usr/bin/env python3
"""Held bounded positive-only cover of the saturated h5 coefficient receipt."""
import argparse
from collections import deque
from hashlib import sha256
import json
from math import comb, gcd, lcm
from pathlib import Path
import re

BASE = "ai-generated/research/"
OLD = "erk12-size6-release-fixed-fold/receipt.json"
HELPER = "erk12-raw15-19-collision-and-second-host-wedge/check_raw15_19_wedge.py"
DIR = "erk12-live-terminal-rho-saturated-h5-coefficients/"
RECEIPT = DIR + "receipt.json"
MANIFEST = DIR + "SHA256SUMS"
PIN = {
    RECEIPT:"f7514a68ced1e1611e272fe0dd8729a8f4d20b8b28a9a520767b08f9e727ba0c",
    MANIFEST:"4afc4f83b3150db23f0524ca33cf5e90786ec374158ad8033beb30d663a39ac0",
    OLD:"d60acd30aa1b74824dc347da7148cef2eb1e9ba713874ff9c87bfd6f6e09eeb6",
    HELPER:"1a56a65555039cbb347e09ea3f87fd9657777632756a772cdde43a9462be6113",
}
PROOF = "06280c84f0e2e7e0d472096a2dc749aed7fc17d257f1f1d4fb3af71ec9c8fdfd"
COEFF = "1b53001dd4e11a0c929596f91c41bf3843e8a4f7ca01998f071e484ef08324bf"
PRIOR_RECEIPT = "ff0de3234bd1f16a5de9f668b0fd4664f82f4e84f8ec9abfa4e962e21f0b7fab"
PRIOR_KEY = "erk12-live-terminal-rho-regular-h5-projection/receipt.json"
REPS = (10,11,12,13,14,15,16,18,19)
N = 11
BERN_LCM = lcm(*(comb(N,k) for k in range(N+1)))
PRIM_LCM = lcm(*range(1,12))
CAP = {"positive_cells":79,"positive_split_trials":48,
       "cover_depth":20,"refine_depth":48,"interval_ops":25000,
       "helper_integration_divisions":0,"rational_endpoint_conversions":22,
       "variable_interval_quotients":33,"raw_interval_endpoint_ratio_divisions":286,
       "candidate_log2_height":20,
       "register_bits":4096,"bytes_each":65536,"receipt_bytes":98304,
       "external_wall_seconds":20,"external_memory_mib":128}
HEX = re.compile(r"-?0x[0-9a-f]+\Z")
SHA = re.compile(r"[0-9a-f]{64}\Z")


def need(ok, why):
    if not ok:
        raise ArithmeticError(why)


def auth(path, sha):
    need(isinstance(sha,str) and SHA.fullmatch(sha), "accepted lowercase SHA-256 required")
    with path.open("rb") as f:
        raw = f.read(CAP["bytes_each"]+1)
    need(0<len(raw)<=CAP["bytes_each"] and sha256(raw).hexdigest()==sha,
         "pinned bytes: "+str(path))
    return raw


def read(a,v):
    need(isinstance(v,list) and len(v)==2 and all(isinstance(x,str) and len(x)<=1027
         and HEX.fullmatch(x) for x in v), "exact dyadic interval shape")
    a["tick"]("read")
    return a["I"](*(int(x,16) for x in v))


def ingress(repo):
    raw = {k:auth(repo/BASE/k,h) for k,h in PIN.items()}
    manifest = {name:h for h,name in
                (line.split() for line in raw[MANIFEST].decode("ascii").splitlines())}
    need(manifest["receipt.json"]==PIN[RECEIPT]
         and manifest["check_saturated_h5_coefficients.py"]==COEFF
         and manifest["written-saturated-h5-eliminant.md"]==PROOF,
         "canonical saturated coefficient receipt manifest")
    r = json.loads(raw[RECEIPT])
    need(r["checker_sha256"]==COEFF and r["proof_sha256"]==PROOF
         and r["status"]=="SATURATED_H5_COEFFICIENT_ENCLOSURES"
         and r["endpoint_scale"]=="2^-768" and r["Z_scale"]==3600**11
         and r["moment_scale"]==3600 and r["padded_Z_degree_bound"]==N
         and r["direct_padded_AZ_vs_resultant_slot_matches"]==13
         and r["inputs"][PRIOR_KEY]==PRIOR_RECEIPT and r["num_new_old_moments"]==0
         and r["prior_arithmetic_recomputed"] is False
         and r["Z0_nonzero_from_accepted_point"] is True
         and r["Z_degree_exact_if_separated"]==N and r["total_ops"]==2272
         and r["counts"]["divide"]==0,
         "separately accepted saturated coefficient receipt only")
    old = json.loads(raw[OLD])
    need(old["endpoint_format"]=="hex endpoints, scaled by 2^-768"
         and old["repeated_group"]==16
         and tuple(z["rep"] for z in old["scalar_groups"])==REPS,
         "fixed raw10, raw11 and gamma identities")
    file = repo/BASE/HELPER
    a = {"__name__":"_pinned_outward_primitives_only","__file__":str(file)}
    exec(compile(raw[HELPER],str(file),"exec",dont_inherit=True),a)
    need(a["NOPS"]==0 and a["BITS"]==768 and not any(a["CT"].values()), "clean helper ingress")
    a["CAP"] = dict(a["CAP"],interval_ops=CAP["interval_ops"],integer_divisions=0,
                    register_bits=CAP["register_bits"])
    a["CT"].update({"dyadic_shift":0,"rational_endpoint":0,"interval_quotient":0})
    Z = tuple(read(a,x) for x in r["Z_ascending_p"])
    A = r["reverse_read"]
    need(len(Z)==N+1 and A["u_system_scale"]==3600**3, "no padded coefficient omitted")

    def bank(k,n,m):
        raw = A[k]
        need(len(raw)==n and all(len(p)==m for p in raw), "bounded affine/quadratic family: "+k)
        return tuple(tuple(read(a,x) for x in p) for p in raw)

    F,G = bank("F",3,2),bank("G",2,2)
    Q,U = bank("Q_ascending_u_then_p",3,4),bank("U_ascending_u_then_p",3,4)
    c10,c11,gamma = tuple(read(a,old["scalar_groups"][i]["clock"]) for i in (0,1,6))
    signs = [1 if i%2==0 else -1 for i in range(N+1)]
    need([z.sign() for z in Z]==signs==r["Z_coefficient_signs"],
         "all Z(-x) coefficients strictly positive; no negative-root replay")
    return a,Z,(F,G,Q,U),(c10,c11,gamma)

def dyadic_shift(a,z,k):
    need(0<=k<=N*CAP["refine_depth"], "bounded fixed dyadic shift")
    a["tick"]("dyadic_shift")
    return a["I"](z.lo>>k, -((-z.hi)>>k))


def direct_t(a,coeff,j,d):
    q = 1<<d
    need(0<j<q and 0<d<=CAP["refine_depth"], "strict interior dyadic endpoint")
    x = a["Z"]
    for k,c in enumerate(coeff):
        x = x+c.by(BERN_LCM*j**k*(q-j)**(N-k))
    return dyadic_shift(a,x,N*d)


def subdivide(a,b):
    row, L, R = b, [b[0]], [b[-1]]
    while len(row)>1:
        nxt = []
        for x,y in zip(row[:-1],row[1:],strict=True):
            a["tick"]("dyadic_shift")
            lo,hi = x.lo+y.lo,x.hi+y.hi
            a["wide"](lo,hi)
            nxt.append(a["I"](lo>>1,-((-hi)>>1)))
        row = nxt
        L.append(row[0])
        R.append(row[-1])
    return L,list(reversed(R))


def variation_max(b):
    states = {0:0}
    for x in b:
        choices = [s for s,possible in ((-1,x.lo<0),(0,x.lo<=0<=x.hi),(1,x.hi>0)) if possible]
        following = {}
        for t,v in states.items():
            for u in choices:
                k = u or t
                w = v+int(t!=0 and u!=0 and t!=u)
                following[k] = max(following.get(k,-1),w)
        states = following
    return max(states.values())


def rational(n,d):
    if d==0:
        return None
    need(d>0,"positive finite projective denominator")
    g = gcd(n,d)
    return [n//g,d//g]


def physical_edges(j,d):
    q = 1<<d
    return [rational(j,q-j),rational(j+1,q-j-1)]


def leaf(j,d,sl,sr,v,lo,hi,status):
    return {"status":status,"dyadic_cell":[j,d],"p_endpoints":physical_edges(j,d),
            "projective_endpoint_signs_in_t_order":[sl,sr],
            "descartes_variation_upper":v,"multiplicity_bounds":[lo,hi]}


def refine(a,coeff,j,d,sl,sr):
    need(sl and sr and sl!=sr,"refinement only after the unique simple bracket is proved")
    while d<CAP["refine_depth"]:
        mid = direct_t(a,coeff,2*j+1,d+1).sign()
        if not mid:
            break
        if mid==sl:
            j,sl = 2*j+1,mid
        else:
            j,sr = 2*j,mid
        d += 1
    return {"dyadic_cell":[j,d],"p_endpoints":physical_edges(j,d),
            "projective_endpoint_signs_in_t_order":[sl,sr]}


def positive_cover(a,coeff):
    bern = [x.by(BERN_LCM//comb(N,k)) for k,x in enumerate(coeff)]
    todo = deque([(0,0,bern)])
    leaves = []
    created,visited,trials = 1,0,0
    initial = variation_max(bern)
    while todo:
        j,d,b = todo.popleft()
        visited += 1
        q = 1<<d
        sl,sr = b[0].sign(), b[-1].sign()
        need(sl!=0 and sr!=0,"all finite cuts separated, infinity leading sign certified")
        v = variation_max(b)
        lo = int(bool(sl and sr and sl!=sr))
        hi = v-((v-lo)%2) if sl and sr else v
        need(0<=lo<=hi,"Descartes and strict endpoint signs agree")
        if hi==0:
            leaves.append(leaf(j,d,sl,sr,v,lo,hi,"ROOT_FREE"))
            continue
        if lo==hi==1 and j+1<q:
            rec = leaf(j,d,sl,sr,v,lo,hi,"ONE_SIMPLE_FINITE_ROOT")
            rec["refined"] = refine(a,coeff,j,d,sl,sr)
            leaves.append(rec)
            continue
        if d>=CAP["cover_depth"] or created+2>CAP["positive_cells"] or trials>=CAP["positive_split_trials"]:
            rec = leaf(j,d,sl,sr,v,lo,hi,"UNRESOLVED")
            rec["reason"] = "UNBOUNDED_TAIL_OR_SUBDIVISION_CAP"
            leaves.append(rec)
            continue
        trials += 1
        l,r = subdivide(a,b)
        mid = l[-1].meet(r[0]).meet(direct_t(a,coeff,2*j+1,d+1))
        if not mid.sign():
            rec = leaf(j,d,sl,sr,v,lo,hi,"UNRESOLVED")
            rec["reason"],rec["midpoint_enclosure"] = "MIDPOINT_SIGN_UNSEPARATED",mid.enc()
            leaves.append(rec)
            continue
        l[-1] = r[0] = mid
        created += 2
        todo.append((2*j,d+1,l))
        todo.append((2*j+1,d+1,r))
    D = CAP["cover_depth"]
    leaves.sort(key=lambda z:z["dyadic_cell"][0]<<(D-z["dyadic_cell"][1]))
    right = 0
    for x in leaves:
        j,d = x["dyadic_cell"]
        l,r = j<<(D-d),(j+1)<<(D-d)
        need(l==right and l<r,"contiguous exact projective cover")
        right = r
    need(right==1<<D and created==visited and 2*len(leaves)==created+1
         and created<=CAP["positive_cells"] and trials<=CAP["positive_split_trials"],
         "closed bounded cover with only licensed cuts")
    L = sum(x["multiplicity_bounds"][0] for x in leaves)
    H = min(initial,sum(x["multiplicity_bounds"][1] for x in leaves))
    need(L<=H,"consistent half-line real root count bounds")
    return {"side":"POSITIVE","var_max_at_entry":initial,
            "cells_visited":visited,"split_trials":trials,"root_multiplicity_bounds":[L,H],
            "unresolved":sum(x["status"]=="UNRESOLVED" for x in leaves),"leaves":leaves}


def horner(a,f,x):
    z = f[-1]
    for c in reversed(f[:-1]):
        z = z*x+c
    return z


def finite_p_box(a,endpoints):
    (x,r),(y,s) = endpoints
    need(0<r and 0<s and x*s<=y*r,"ordered finite rational endpoints")
    a["tick"]("rational_endpoint")
    a["tick"]("rational_endpoint")
    need(a["CT"]["rational_endpoint"]<=CAP["rational_endpoint_conversions"],
         "only two endpoint conversions per possible root")
    return a["I"](x*a["S"]//r,-((-y*a["S"])//s))


def interval_quotient(a,x,y):
    need(y.sign()!=0,"separated denominator only")
    a["tick"]("interval_quotient")
    need(a["CT"]["interval_quotient"]<=CAP["variable_interval_quotients"],
         "only three ratio reads per possible root")
    lows,highs = [],[]
    for v in (x.lo,x.hi):
        for w in (y.lo,y.hi):
            n,d = v*a["S"],w
            if d<0:
                n,d = -n,-d
            a["wide"](n,d)
            lows.append(n//d)
            highs.append(-((-n)//d))
    return a["I"](min(lows),max(highs))


def shape_filter(a,sys,clocks,endpoints):
    # Only for an independently proved finite, unique simple projected root.
    Fp,Gp,Qp,Up = sys
    c10,c11,gamma = clocks
    p = finite_p_box(a,endpoints)
    ans = {"p":p.enc()}

    def end(status,reason):
        return dict(ans,status=status,reason=reason)

    q0,q1,q2 = tuple(horner(a,x,p) for x in Qp)
    D = q1*q1-(q0*q2).by(4)
    ans["Q_real_discriminant"] = D.enc()
    if q2.sign() and D.sign()==-1:
        return end("NO_REAL_U_IN_BRACKET","strictly negative exact quadratic discriminant")
    A,A1,A2 = tuple(horner(a,x,p) for x in Fp)
    if not A.sign():
        return end("UNRESOLVED","A=F0 divisor sign not separated")
    u0,u1,u2 = tuple(horner(a,x,p) for x in Up)
    Ii,Jj = q2*u0-u2*q0,q2*u1-u2*q1
    ans["common_linear_slope"] = Jj.enc()
    if not Jj.sign():
        return end("UNRESOLVED","common-linear slope not separated; no root discarded")
    u = interval_quotient(a,Ii.by(-1),Jj)
    ans["u"] = u.enc()
    height = a["S"]<<CAP["candidate_log2_height"]
    bounded = lambda x: -height<=x.lo<=x.hi<=height
    if not bounded(u):
        return end("UNRESOLVED","computational height guard on u")
    d = A1-u*A
    ans["d"] = d.enc()
    if not d.sign():
        return end("UNRESOLVED","genuine d=0 boundary not separated")
    B0,B1 = tuple(horner(a,x,p) for x in Gp)
    q_at_u,u_at_u = horner(a,(q0,q1,q2),u),horner(a,(u0,u1,u2),u)
    need(not q_at_u.sign() and not u_at_u.sign(),
         "derived exact common-root residue must be enclosed in both physical polynomials")
    ans["exact_zero_Q_U_residue_enclosures"] = [q_at_u.enc(),u_at_u.enc()]
    s = interval_quotient(a,A2-u*A1,d)
    w = interval_quotient(a,B1-u*B0,d)
    ans["s"],ans["w"] = s.enc(),w.enc()
    if not all(bounded(x) for x in (p,s,w)):
        return end("UNRESOLVED","computational height guard on recovered early clocks")

    nine = (("0",a["Z"]),("a",a["A0"]),("raw10",c10),("raw11",c11),
            ("raw12",p),("raw13",w),("raw14",s),("raw15",u),("gamma",gamma))
    sites = nine+(("raw18_rho",a["RHO"]),("raw19_one",a["O"]))
    for i,(key,x) in enumerate(sites):
        for name,y in sites[:i]:
            gap = x-y
            if gap.zero():
                ans["collision_labels"] = [name,key]
                return end("COLLISION_NOT_IN_DISTINCT_CHART","proved equal scalar labels")
            if not gap.sign():
                ans["unseparated_labels"] = [name,key]
                return end("UNRESOLVED","overlapping site enclosures do not prove a collision")

    W = [a["O"]]
    for _,x in nine:
        W = a["pmul"](W,(x.by(-1),a["O"]))
    need(len(W)==10,"one shared literal nine-site monic factor")
    J0 = a["total"](x.by(PRIM_LCM//(i+1)) for i,x in enumerate(W))
    J1 = a["total"](x.by(PRIM_LCM//(i+2)) for i,x in enumerate(W))
    rho_num,one_num = J1-J0,J1-a["RHO"]*J0
    ans["terminal_cardinal_numerator_scale"] = PRIM_LCM
    ans["terminal_cardinal_numerators_rho_one"] = [rho_num.enc(),one_num.enc()]
    if rho_num.zero() or one_num.zero():
        return end("TERMINAL_WEIGHT_NOT_LIVE","proved zero exact cardinal numerator")
    if not (rho_num.sign() and one_num.sign()):
        return end("UNRESOLVED","could not certify both terminal weights live")
    return end("CERTIFIED_NECESSARY_REAL_SCALAR_PAIR",
               "four scalar moments and distinct live terminal quadrature support, not a tableau")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo",type=Path,required=True)
    args = ap.parse_args()
    a,Z,sys,clocks = ingress(args.repo)
    pos = positive_cover(a,Z)
    unique = [z for z in pos["leaves"] if z["status"]=="ONE_SIMPLE_FINITE_ROOT"]
    need(len(unique)<=N,"disjoint simple brackets are bounded by the exact degree cap")
    for z in unique:
        z["shape_filter"] = shape_filter(a,sys,clocks,z["refined"]["p_endpoints"])
    lower,upper = pos["root_multiplicity_bounds"]
    raw_ratio_divisions = a["CT"]["rational_endpoint"]+8*a["CT"]["interval_quotient"]
    need(lower<=upper and a["CT"]["divide"]==0
         and raw_ratio_divisions<=CAP["raw_interval_endpoint_ratio_divisions"],
         "bounded real count, fixed-scale integration and guarded ratio ledger")
    out = {"positive_cover":pos,
           "negative_cover":{"status":"ROOT_FREE_BY_STRICT_Z_OF_MINUS_P_COEFFICIENT_SIGNS",
                             "root_multiplicity_bounds":[0,0],"subdivision_run":False},
           "scope":"positive real p-projection of live distinct (rho,1), regular d!=0, h5-paid scalar equations",
           "not_claimed":"no tableau; no inference for d=0, unpaid h5, or general contact/collision branches",
           "coefficient_receipt_sha256":PIN[RECEIPT],
           "coefficient_checker_sha256":COEFF,"proof_sha256":PROOF,
           "checker_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
           "zero_p":"STRICTLY_POSITIVE_Z_AT_ORIGIN",
           "polynomial_degree":N,"global_projected_real_multiplicity_bounds":[lower,upper],
           "endpoint_scale":"2^-768","positive_projective_scale":"p=t/(1-t)",
           "inputs":PIN,"caps":CAP,"counts":a["CT"],"total_ops":a["NOPS"],
           "raw_interval_endpoint_ratio_divisions":raw_ratio_divisions,
           "maximum_register_bits":a["PEAK"]}
    data = json.dumps(out,sort_keys=True,separators=(",",":"))
    need(len(data.encode("utf-8"))<=CAP["receipt_bytes"],"bounded cover receipt")
    print(data)


if __name__=="__main__":
    main()
