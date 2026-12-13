#!/usr/bin/env python3
"""Held distinct-clock-one crossed cubic, real roots and early denominator audit."""
import argparse
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

BASE = "ai-generated/research/"
OLD = "erk12-size6-release-fixed-fold/receipt.json"
H3 = "erk12-late-three-clock-rank-determinant/receipt.json"
HELPER = "erk12-raw15-19-collision-and-second-host-wedge/check_raw15_19_wedge.py"
BASIS = "erk12-movable-raw12-h3-affine-pencil/receipt.json"
ORD = "erk12-moving-raw13-two-quadratic-resultant/receipt.json"
PROOF = "4eec574e84c634632912c623cd375c3dce04e1acaa55b26becc063b6f1362e99"
PIN = {
    OLD: "d60acd30aa1b74824dc347da7148cef2eb1e9ba713874ff9c87bfd6f6e09eeb6",
    H3: "b41591110f3fb590bfba4e4f182ba8bdf7fe2d13eab3869f9406c66656b08d64",
    HELPER: "1a56a65555039cbb347e09ea3f87fd9657777632756a772cdde43a9462be6113",
    BASIS: "0e282ba221af904ef46dc0ed7ad688dd0dec7264ee84162618cab5a081b844f7",
    ORD: "5a79d76950376595d8e3d360bb265264089b52a037fdf6f9910e1a3152a1f5db",
}
CAP = {"bytes_each":65536, "receipt_bytes":32768, "interval_ops":64000,
       "integer_divisions":24, "register_bits":4096, "root_bound":1<<48,
       "root_width_bits":96, "splits":768, "finite_probes":5000,
       "external_wall_seconds":20, "external_memory_mib":192}
REPS = (10,11,12,13,14,15,16,18,19)


def need(ok, label):
    if not ok:
        raise ArithmeticError(label)


def auth(path, digest):
    with path.open("rb") as f:
        raw = f.read(CAP["bytes_each"]+1)
    need(0 < len(raw) <= CAP["bytes_each"] and sha256(raw).hexdigest() == digest,
         "pinned input: " + str(path))
    return raw


def ingress(repo, proof):
    auth(proof, PROOF)
    raw = {key:auth(repo / BASE / key, v) for key,v in PIN.items()}
    old,h3,basis,ordinary = map(json.loads,(raw[OLD],raw[H3],raw[BASIS],raw[ORD]))
    need(old["endpoint_format"] == "hex endpoints, scaled by 2^-768"
         and old["repeated_group"] == 16 and tuple(z["rep"] for z in old["scalar_groups"]) == REPS
         and h3["endpoint_scale"] == basis["endpoint_scale"] == ordinary["endpoint_scale"] == "2^-768",
         "original position order and scales")
    need(ordinary["status"] == "NONZERO_MOVING_RAW13_QUADRATIC_RESULTANT" and ordinary["sign"] == 1
         and ordinary["coefficient_signs"] == [[1,-1,1],[-1,1,-1]]
         and ordinary["inputs"][BASIS] == PIN[BASIS]
         and basis["status"] == "NONZERO_MOVABLE_RAW12_H3_PENCIL" and basis["sign"] == -1
         and basis["base_moment_scale"] == 60 and basis["column_scales"] == [3600,3600,60,60]
         and basis["inputs"][H3] == PIN[H3] and ordinary["inputs"][OLD] == PIN[OLD]
         and basis["inputs"][OLD] == PIN[OLD],
         "paid ordinary two exact quadratics and common invertible basis")
    name = repo / BASE / HELPER
    p = {"__name__":"_outward_primitives_only","__file__":str(name)}
    exec(compile(raw[HELPER],str(name),"exec",dont_inherit=True),p)
    need(p["NOPS"] == 0 and p["BITS"] == 768, "only install authenticated interval primitives")
    p["CAP"] = dict(p["CAP"],interval_ops=CAP["interval_ops"],
                    integer_divisions=CAP["integer_divisions"],register_bits=CAP["register_bits"])
    read = p["read"]
    c = {z["rep"]:read(z["clock"]) for z in old["scalar_groups"] if z["rep"] in (10,11,12,16)}
    B = tuple(tuple(map(read,col)) for col in basis["raw_columns"])
    d = read(basis["determinant"])
    f,g = tuple(map(read,ordinary["f_ascending"])),tuple(map(read,ordinary["g_ascending"]))
    cr_a,cr_b = tuple(map(read,ordinary["cramer_a"])),tuple(map(read,ordinary["cramer_b"]))
    need(len(B)==4 and all(len(col)==4 for col in B) and d.sign()==-1
         and len(f)==len(g)==3 and f[2].sign()==1 and g[2].sign()==-1
         and len(cr_a)==len(cr_b)==4, "basis, signs and affine Cramer widths")
    M = [read(basis["base_moment_M0"])]
    moments = tuple(map(read,h3["joined_m0_to_m5"]))
    need(len(moments)==6,"six old h3 moments only")
    for z in moments:
        M.append(z.by(60)+c[12]*M[-1])
    return p,c,B,d,f,g,cr_a,cr_b,M


def four(p,cols):
    a,b,c,d = cols
    terms = []
    for i,j in combinations(range(4),2):
        k,l = [q for q in range(4) if q not in (i,j)]
        t=(a[i]*b[j]-a[j]*b[i])*(c[k]*d[l]-c[l]*d[k])
        terms.append(t.by(-1) if (i+j+1)%2 else t)
    return p["total"](terms)


def horner(p,coef,x):
    ans = p["Z"]
    for a in reversed(coef):
        ans=ans*x+a
    return ans


def cubic(p,B,f,g):
    e=(p["O"],)*4
    C=tuple(four(p,B[:i]+(e,)+B[i+1:]) for i in range(4))
    F_e,G_e=(C[1],C[0]),(C[3],C[2])
    u,v=p["pmul"](list(f),list(G_e)),p["pmul"](list(g),list(F_e))
    coeff=tuple(a-b for a,b in zip(u,v,strict=True))
    check=(f[0]*C[3]-g[0]*C[1],
           f[1]*C[3]+f[0]*C[2]-g[1]*C[1]-g[0]*C[0],
           f[2]*C[3]+f[1]*C[2]-g[2]*C[1]-g[1]*C[0],
           f[2]*C[2]-g[2]*C[0])
    return tuple(a.meet(b) for a,b in zip(coeff,check,strict=True)),C,F_e,G_e


def chain_for(coef):
    f=list(coef)
    while len(f)>1 and f[-1].zero():
        f.pop()
    if not f[-1].sign():
        return None,"DEGREE_UNSEPARATED"
    n=len(f)-1
    if n==0:
        return ([f],0),None
    chain=[f,[f[i].by(i) for i in range(1,n+1)]]
    if n==1:
        return (chain,n),None
    if n==2:
        c,b,a=f
        constant=a*(b*b-(a*c).by(4))
    else:
        d,c,b,a=f
        A=(a*(b*b-(a*c).by(3))).by(2)
        B=a*(b*c-(a*d).by(9))
        if not A.sign():
            if A.zero() and B.sign():
                chain.append([B])
                return (chain,n),None
            return None,"QUADRATIC_REMAINDER_LEAD_UNSEPARATED"
        chain.append([B,A])
        constant=((a*B*B).by(3)-(b*A*B).by(2)+c*A*A).by(-1)
    if not constant.sign():
        return None,"STURM_CONSTANT_UNSEPARATED_OR_REPEATED"
    chain.append([constant])
    return (chain,n),None


def changes(signs):
    return sum(a != b for a,b in zip(signs[:-1],signs[1:],strict=True))


def isolate(p,coef):
    ready,why=chain_for(coef)
    if ready is None:
        return None,[],[],why,0
    chain,n=ready
    if n==0:
        return 0,[],[],"CERTIFIED_CONSTANT",0
    left=changes([g[-1].sign() * (-1)**(len(g)-1) for g in chain])
    right=changes([g[-1].sign() for g in chain])
    count=left-right
    need(0<=count<=n,"exact Sturm count")
    lead=chain[0][-1]
    lower=min(abs(lead.lo),abs(lead.hi))
    higher=max(abs(v) for a in chain[0][:-1] for v in (a.lo,a.hi))
    bound=2+(higher+lower-1)//lower
    if not count:
        return 0,[],[],"CERTIFIED_NO_REAL_ROOT",0
    if bound>CAP["root_bound"]:
        return count,[],[],"ROOT_COUNT_ONLY_BOUND_CAP",0
    S,I=p["S"],p["I"]
    span=bound*S
    target=S>>CAP["root_width_bits"]
    to_do=[(-span,span,left,right)]
    resolved=[]; unresolved=[]; probes=0; splits=0
    while to_do:
        lo,hi,lv,rv=to_do.pop()
        q=lv-rv
        if not q:
            continue
        if q==1 and hi-lo<=target:
            resolved.append((lo,hi))
            continue
        split=None
        if splits<CAP["splits"]:
            for j in (4,2,6,1,3,5,7):
                at=(lo*(8-j)+hi*j)//8
                if not lo<at<hi or probes>=CAP["finite_probes"]:
                    continue
                probes+=1
                signs=[horner(p,g,I(at,at)).sign() for g in chain]
                if all(signs):
                    mid=changes(signs)
                    need(rv<=mid<=lv,"Sturm variation monotonicity")
                    split=(at,mid)
                    break
        if split is None:
            unresolved.append((lo,hi,q))
            continue
        splits+=1
        at,mid=split
        if lv>mid:
            to_do.append((lo,at,lv,mid))
        if mid>rv:
            to_do.append((at,hi,mid,rv))
    need(len(resolved)+sum(t[2] for t in unresolved)==count,"all real roots accounted for")
    return count,sorted(resolved),sorted(unresolved),(
        "CERTIFIED_COMPLETE_SIMPLE_REAL_ROOT_BRACKETS" if not unresolved else "CERTIFIED_PARTIAL_ROOT_BRACKETS"),probes


def ratio(p,a,b):
    need(b.sign()!=0,"guarded interval denominator")
    p["tick"]("divide")
    numer=(a.lo*p["S"],a.hi*p["S"])
    p["wide"](*numer)
    pairs=[(i,j) for i in numer for j in (b.lo,b.hi)]
    return p["I"](min(i//j for i,j in pairs),max(-((-i)//j) for i,j in pairs))


def early_shape(p,t,c,M,d,f,g,cr_a,cr_b,C,F_e,G_e):
    info={"p":t.enc()}
    A0,A2 = cr_a[0]-t*cr_b[0],cr_a[2]-t*cr_b[2]
    shapes=[]
    for poly,epoly in ((f,F_e),(g,G_e)):
        z,E=horner(p,poly,t),horner(p,epoly,t)
        den=A0*E-C[0]*z
        a_num=z*C[2]-E*A2
        if den.zero() and (z.sign() or E.sign()):
            return dict(info,status="INCONSISTENT_RECOVERY_SYSTEM")
        if den.sign() and a_num.zero() and E.sign():
            return dict(info,status="NO_FINITE_W")
        if den.sign() and a_num.sign():
            shapes.append(p["O"]-ratio(p,d*E,a_num))
    if not shapes:
        return dict(info,status="W_RECOVERY_DENOMINATORS_UNSEPARATED")
    w=shapes[0]
    for other in shapes[1:]:
        w=w.meet(other)
    info["w"]=w.enc()
    const=(p["Z"],p["A0"],p["RHO"],c[10],c[11],c[16],p["O"])

    def labels(values):
        diffs=[x-y for k,x in enumerate(values) for y in const+tuple(values[:k])]
        return "EXACT_CLOCK_COLLISION_OR_CONTACT" if any(x.zero() for x in diffs) else (
            "CLOCK_DISTINCTNESS_UNSEPARATED" if any(not x.sign() for x in diffs) else None)

    first=labels((t,w))
    if first:
        return dict(info,status=first)
    m=tuple(M[i+2]-(t+w)*M[i+1]+t*w*M[i] for i in range(5))
    primitive=tuple((m[0]-m[i+1]).by(12//(i+1)) for i in range(4))
    gamma=c[16]
    def moment_T(q,i):
        return (p["O"]+gamma)*q[i+1]-q[i+2]-gamma*q[i]
    J=tuple(moment_T(primitive,i) for i in range(2))
    B=tuple(moment_T(m,i) for i in range(2))
    A=tuple(moment_T(m,i+1) for i in range(2))
    den=J[0]*B[1]-J[1]*B[0]
    num=J[0]*A[1]-J[1]*A[0]
    info["h4_s_den"]=den.enc()
    info["h4_s_num"]=num.enc()
    if den.zero() and num.sign():
        return dict(info,status="H4_SHIFTED_MASK_INCONSISTENT")
    if not den.sign():
        return dict(info,status="H4_S_DENOMINATOR_UNSEPARATED")
    s=ratio(p,num,den)
    info["s"]=s.enc()
    return dict(info,status=labels((t,w,s)) or "REGULAR_EARLY_SCALAR_CANDIDATE_ONLY")


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--repo",type=Path,required=True)
    parser.add_argument("--shifted-proof",type=Path,required=True)
    args=parser.parse_args()
    p,c,B,d,f,g,cr_a,cr_b,M=ingress(args.repo,args.shifted_proof)
    coef,C,F_e,G_e=cubic(p,B,f,g)
    count,real,unresolved,status,probes=isolate(p,coef)
    I=p["I"]
    out={"status":status,"exact_real_root_count":count,
         "cubic_ascending":[x.enc() for x in coef],
         "Cramer_one_column":[x.enc() for x in C],
         "isolated_early_shapes":[early_shape(p,I(lo,hi),c,M,d,f,g,cr_a,cr_b,C,F_e,G_e)
                                  for lo,hi in real],
         "unresolved_root_brackets":[{"p":I(lo,hi).enc(),"count":n} for lo,hi,n in unresolved],
         "scope":"distinct scalar sites, raw19 at one, guarded live raw18; necessary early p,w,s only",
         "not_claimed":"no u/v pencil, physical tap completion, or unrestricted stage bound",
         "endpoint_scale":"2^-768","finite_sturm_probes":probes,
         "inputs":PIN,"proof_sha256":PROOF,"caps":CAP,"counts":p["CT"],
         "total_ops":p["NOPS"],"maximum_register_bits":p["PEAK"],
         "checker_sha256":sha256(Path(__file__).read_bytes()).hexdigest()}
    output=json.dumps(out,sort_keys=True,separators=(",",":"))
    need(len(output.encode("utf-8"))<=CAP["receipt_bytes"],"one bounded receipt")
    print(output)


if __name__ == "__main__":
    main()
