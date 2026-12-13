"""Held exact dyadic sign test for the sole observed original tenth quadratic."""
from base64 import b64decode, b64encode
from hashlib import sha256
from json import dumps, loads
from math import comb
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit
from time import process_time
import sys

BASE = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-"
ALG = BASE + "off-marker-compatible-old-square-rank-one-tenth-degree48-algebra-only-selector"
ALG_SRC = "f6e4adc7ec0ce8d8585375a8e92240ae23a6abde674f92341e4bd8b33b781c61"
ALG_REC = "ea0c8fec14237f920b6e35a2a487c97b1357df329b1fd7faf9784aac73ad6c9c"
ALG_CUT = b'\n    progress("paid-original-tenth-polynomial",raw_degree=BB.deg(),new_products=stats["new_products"])\n'
ALG_CUT_SHA = "3cf4c96481ed52d079b69ad93d1260db3a840bd50ccfa0aa7d717e540bef361d"
R_HASH = "75c7e512c5dbcbc39807f889dcf712c34385d69f0fd5f1840722c8c1f8b4509f"
DISCS = ("82212187d7618823f2c8648c55a9ba987b59eef58b928ad93a9fbc7dfa0aae9f",
         "47b9100c2509459fd62be057cba9c178cdf6e109a61b8bf01ac250dd3d5c8eba")
B_HASHES = ("56dd24a3ba0463cebcadc0c870d52e5166edfcf001f2691c1d918cc10bafb672",
            "cabbe505fc8d97ca9a20fcb9287ff2ca52001245b8d7f07787afd9837b0a3c0a",
            "273556238327e4253fa567b49e76c5e1b61334362e2191ac30415481db62e18f")
PAIR = {"++":21,"+-":2,"-+":1,"--":0}
NREAL, ISO_NODES, ISO_DEPTH = 24,2048,160
REF_STEPS, REF_DEPTH, I_BITS, OUT_BYTES = 24576,1024,262144,32768
START = process_time()
SOFT_DEADLINE = 47.0


class Open(Exception):
    pass


def need(ok, why):
    if not ok:
        raise Open(why)


def budget():
    need(process_time()-START<SOFT_DEADLINE,"voluntary exact CPU deadline")


def phase(label, **data):
    print(dumps(dict(phase=label,cpu_s=round(process_time()-START,3),**data),
                sort_keys=True,separators=(",",":")),file=sys.stderr,flush=True)


def fixed(path, digest, cap):
    with path.open("rb") as f:
        data = f.read(cap+1)
    if len(data)>cap or sha256(data).hexdigest()!=digest:
        raise ValueError("invalid fixed input: "+str(path))
    return data


def sealed_prefix(data, marker, size, digest):
    if data.count(marker)!=1:
        raise ValueError("invalid exact source cut")
    p = data.split(marker,1)[0]
    if len(p)!=size or sha256(p).hexdigest()!=digest:
        raise ValueError("wrong exact source prefix")
    return p


def receiver(encoded, K, h):
    need(type(encoded) is str and len(encoded)==13276,"wrong observed base64 size")
    raw = b64decode(encoded,validate=True)
    need(len(raw)==9956 and b64encode(raw).decode("ascii")==encoded
         and sha256(raw).hexdigest()==R_HASH,"receiver word authentication")
    off = 0

    def item():
        nonlocal off
        need(off+5<=len(raw),"truncated integer header")
        sign = raw[off]
        n = int.from_bytes(raw[off+1:off+5],"big")
        off += 5
        need(sign in (0,1) and 1<=n<=16384 and off+n<=len(raw),"invalid integer framing")
        v = raw[off:off+n]
        off += n
        need(bool(v[0]) or (n==1 and sign==0),"noncanonical signed magnitude")
        u = int.from_bytes(v,"big")
        return -u if sign else u

    n,d = item(),item()
    need(1<=n<=48 and d>0,"receiver length or denominator")
    a = [item() for _ in range(n)]
    need(off==len(raw) and a[-1]!=0,"receiver trailing data or zero leading coefficient")
    r = K.Q(a)/K.c(d)
    need(r.degree()==n-1 and h["bits"](r,h["FIELD_BITS"])==(a,d)
         and h["wire"](r)==R_HASH,"receiver canonical rational field normalization")
    return r


def inputs(fl, root):
    provider_path = root/ALG/"replay.py"
    src = fixed(provider_path,ALG_SRC,24576)
    pre = sealed_prefix(src,ALG_CUT,11953,
                        "3cf4c96481ed52d079b69ad93d1260db3a840bd50ccfa0aa7d717e540bef361d")
    Benv = {"__name__":"_only_B_coefficients","__file__":str(provider_path)}
    exec(compile(pre+b"\n    return BB.a\n","<sealed actual B-only coefficient slice>","exec"),Benv)
    old_path = root/Benv["PREV"]/"replay.py"
    old = fixed(old_path,Benv["PREV_SRC"],16384)
    old_pre = sealed_prefix(old,Benv["CUT"],9093,Benv["CUT_SHA"])
    h = {"__name__":"_old_coefficient_definitions","__file__":str(old_path)}
    exec(compile(old_pre+b"\n    return locals()\n","<sealed old coefficient definitions>","exec"),h)
    h["Open"] = Open

    prev = [loads(line) for line in fixed(root/Benv["PREV"]/"receipt.txt",Benv["PREV_REC"],4096).splitlines()]
    ar = loads(fixed(root/ALG/"receipt.txt",ALG_REC,16384))
    components = ar.get("parts")
    need(len(prev)==3 and prev[1].get("degree")==48 and prev[1].get("queries")==[24,22,20,18]
         and prev[1].get("simultaneous_signs")==PAIR and prev[1].get("receiver_wire")==R_HASH
         and tuple(prev[1].get("discriminant_wires",()))==DISCS,
         "old exact sign and receiver receipt guards")
    need(ar.get("head_rows_solved")==ar.get("signed_chains")==0
         and ar.get("raw_degree")==ar.get("radical_degree")==2
         and ar.get("degree48")==48 and ar.get("old_real_embeddings")==21
         and ar.get("r_wire")==R_HASH and ar.get("r_wire_bytes")==9956
         and tuple(ar.get("B_coefficients",()))==B_HASHES
         and ar.get("quadratic_real_count")=="OPEN" and len(components)==1
         and components[0].get("degree")==2 and components[0].get("pivot")=="D_g"
         and components[0].get("status")=="OPEN necessary affine-square support"
         and tuple(components[0].get("raw_Y_support",()))==B_HASHES,
         "whole pinned quadratic is still the original affine-square support")

    path = root/h["PROJ"]
    target = h["fields"](fixed(path/"receipt.txt",h["REC_SHA"],8192))[1]
    need(target.get("degree")==48,"wrong authorized exact field")
    p = target["factor"]
    # No r-gcd or p48/p48' Euclidean chain: the authenticated irreducible
    # factor is already known separable in characteristic zero.
    K = h["Field"].__new__(h["Field"])
    K.Q,K.c = fl.fmpq_poly,fl.fmpq
    K.f = K.Q(p)
    K.zero,K.one,K.t = (K.Q(a) for a in ([],[1],[0,1]))
    need(K.f.degree()==48 and len(p)==49,"fixed p48 degree")
    r = receiver(ar["r_wire_b64"],K,h)
    phase("authenticated-receiver-word")

    coeffs = h["prefix"](path/"replay.py")
    (fbd,F),(gbd,G) = coeffs["build"](fl,coeffs["midpoint"]())
    need(fbd==(14,5) and gbd==(18,6),"wrong literal old coefficient degrees")
    for C,n in ((F,5),(G,6)):
        a = [K.red(K.Q(v)) for v in C]
        need(len(a)==n+1 and a[-1],"true inherited r-degree")
        v = K.zero
        for c in reversed(a):
            v = K.mul(v,r)+c
        need(not v,"literal Horner receiver equation")
    phase("paid-both-literal-Horner-remainders")

    budget()
    old = h["old_guards"](K,r,{"exact_guard_groups":[]})
    need(old is not None and tuple(h["wire"](old[s]) for s in ("nq","nt"))==DISCS,
         "old actual guards and authenticated two discriminants")
    budget()
    stats = dict(new_products=0,pseudo_steps=0)
    B = Benv["screen"](h,K,r,old,stats,{})
    need(len(B)==3 and B[2] and tuple(h["wire"](z) for z in B)==B_HASHES,
         "exact B coefficient digests and true degree")
    nd = K.mul(B[1],B[1])-4*K.mul(B[0],B[2])
    need(nd,"observed squarefree quadratic must have nonzero discriminant")
    a = []
    for f in (old["nq"],old["nt"],nd):
        w,den = h["bits"](f,h["FIELD_BITS"])
        need(w and den>0,"exact integer sign representative")
        a.append(w)
    return p,a,h["wire"](nd)


def intcap(*x):
    need(all(v.bit_length()<=I_BITS for v in x),"exact interval integer height cap")


def point(a,x,k):
    # Numerator of a(x/2^k) with positive denominator.
    p = a[-1]
    for i,c in enumerate(reversed(a[:-1]),1):
        p = p*x+(c << (i*k))
        intcap(p)
    return (p>0)-(p<0)


def variation(a,l,u,k,binom):
    # D^n(1+z)^n a((l+u*z)/(D(1+z))), D=2^k.
    v = [a[-1]]
    for i,c in enumerate(reversed(a[:-1]),1):
        C = c << (i*k)
        row = [0]*(i+1)
        for j in range(i+1):
            row[j] = C*binom[i][j]+(v[j]*l if j<i else 0)+(v[j-1]*u if j else 0)
        intcap(*row)
        v = row
    s = [(z>0)-(z<0) for z in v if z]
    return sum(x!=y for x,y in zip(s,s[1:]))


def halves(a,I):
    l,u,k,sl,su = I
    mid = l+u
    sm = point(a,mid,k+1)
    need(sm in (-1,1),"unexpected exact dyadic root in p48")
    return (2*l,mid,k+1,sl,sm),(mid,2*u,k+1,sm,su)


def isolate(a,stats):
    R = 64
    need((R-1)*abs(a[-1])>max(abs(u) for u in a[:-1]),"fixed Cauchy radius guard")
    s,t = point(a,-R,0),point(a,R,0)
    need(s and t,"unexpected endpoint root")
    binom = [[comb(i,j) for j in range(i+1)] for i in range(len(a))]
    stack = [(-R,R,0,s,t)]
    ans = []
    message = None
    try:
        while stack and len(ans)<NREAL:
            budget()
            need(stats["descartes_nodes"]<ISO_NODES,"Descartes node cap")
            l,u,k,sl,su = I = stack.pop()
            stats["descartes_nodes"] += 1
            var = variation(a,l,u,k,binom)
            if var==0:
                need(sl==su,"sign-changing interval with zero Descartes variation")
                continue
            if var==1:
                need(sl!=su,"one variation without exact sign change")
                ans.append(I)
            else:
                need(k<ISO_DEPTH,"Descartes isolation depth cap")
                left,right = halves(a,I)
                stack.extend((right,left))
        if len(ans)!=NREAL:
            message = "fewer than the 24 pinned root intervals"
    except Open as err:
        message = str(err)
    need(all(a0[1]*(1<<b0[2])<=b0[0]*(1<<a0[2])
             for a0,b0 in zip(ans,ans[1:])), "isolation intervals overlap")
    return ans,message


def enclose(a,l,u,k):
    # Exact interval Horner: both integers have one known positive scale.
    lo = hi = a[-1]
    for i,c in enumerate(reversed(a[:-1]),1):
        corners = (lo*l,lo*u,hi*l,hi*u)
        C = c << (i*k)
        lo,hi = min(corners)+C,max(corners)+C
        intcap(lo,hi)
    return 1 if lo>0 else -1 if hi<0 else 0


def interval(I):
    l,u,k,sl,su = I
    return dict(left_hex=format(l,"x"),right_hex=format(u,"x"),dyadic_exponent=k,
                endpoint_signs=[sl,su])


def classify(p,ns,I,stats):
    q=t=b=0
    stride = 12
    try:
        while True:
            budget()
            l,u,k,_,_ = I
            if not q:
                q = enclose(ns[0],l,u,k)
            if not t:
                t = enclose(ns[1],l,u,k)
            if q and t:
                if q<0 or t<0:
                    return I,q,t,None,None
                b = enclose(ns[2],l,u,k)
                if b:
                    return I,q,t,b,None
            need(k<REF_DEPTH,"dyadic sign depth cap")
            target = min(REF_DEPTH,k+stride)
            for _ in range(target-k):
                budget()
                need(stats["root_refinements"]<REF_STEPS,"global p48 sign-refinement cap")
                L,R = halves(p,I)
                need((L[3]!=L[4])!=(R[3]!=R[4]),"lost exact sign-changing interval")
                I = L if L[3]!=L[4] else R
                stats["root_refinements"] += 1
            stride = min(128,2*stride)
    except Open as err:
        return I,q,t,b or None,str(err)


def main():
    if len(sys.argv)!=1 or not __debug__:
        raise ValueError("one fixed interval sign test")
    setrlimit(RLIMIT_CPU,(50,55))
    setrlimit(RLIMIT_AS,(512*2**20,512*2**20))
    import flint as fl
    if fl.__version__!="0.9.0":
        raise ValueError("wrong pinned exact coefficient interface")
    root = Path(__file__).resolve().parent.parent
    st = dict(descartes_nodes=0,root_refinements=0,signed_chains=0,old_r_gcds=0)
    out = {}
    try:
        p,ns,disc = inputs(fl,root)
        out.update(B_coefficients=B_HASHES,B_discriminant=disc,r_wire=R_HASH)
        phase("paid-exact-three-sign-polynomials")
        intervals,reason = isolate(p,st)
        phase("isolated-fixed-real-roots",found=len(intervals),descartes_nodes=st["descartes_nodes"])
        if reason:
            out.update(status="OPEN root isolation",reason=reason,unisolated_real_roots=NREAL-len(intervals),
                       certified_intervals=[interval(I) for I in intervals],real_Y_candidates=None)
        else:
            records = []
            old_counts = dict.fromkeys(PAIR,0)
            lo=neg=opaque=0
            for i,I in enumerate(intervals,1):
                J,q,t,b,msg = classify(p,ns,I,st)
                row = dict(interval(J),embedding=i,old_signs=[q or None,t or None],
                           B_discriminant_sign=b)
                if msg:
                    row.update(status="OPEN sign",reason=msg)
                    opaque += 1
                else:
                    row["status"] = "proved signs"
                if q and t:
                    label = ("+" if q>0 else "-")+("+" if t>0 else "-")
                    old_counts[label] += 1
                    if label=="++" and b:
                        lo += int(b>0)
                        neg += int(b<0)
                records.append(row)
            need(all(old_counts[x]<=PAIR[x] for x in PAIR),"interval signs contradict old pinned joint signs")
            if not opaque:
                need(old_counts==PAIR and lo+neg==21,"unchanged exact old joint count")
            out.update(status=("OPEN unresolved embedding signs" if opaque else
                               "OPEN necessary real Y candidates" if lo else "EMPTY real tenth support"),
                       old_signs_certified=old_counts,unresolved_embeddings=opaque,intervals=records,
                       positive_eligible_certified=lo,negative_eligible_certified=neg,
                       real_Y_candidates=None if opaque else 2*lo)
    except Open as err:
        out.update(status="OPEN coefficient or interval guard",reason=str(err),real_Y_candidates=None)
    out["operations"] = st
    data = (dumps(out,sort_keys=True,separators=(",",":"))+"\n").encode()
    if len(data)>OUT_BYTES:
        raise ValueError("final receipt byte cap")
    sys.stdout.buffer.write(data)
    sys.stdout.buffer.flush()


if __name__=="__main__":
    main()
