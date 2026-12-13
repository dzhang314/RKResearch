"""Held two small head norms; no old-square or degree-455 fibre reconstruction."""
from base64 import b64decode, b64encode
from hashlib import sha256
from json import loads, dumps
from math import gcd
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit
from signal import SIGALRM, alarm, signal
import sys
from zlib import compress, decompressobj

PIN_SHA = "2f70bddc50ad2effb8fdd14f6ed6afc481dd3b5957b5d6a3483200f7f1126db4"
PIN_COUNT = 11
P1SLUG = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-off-marker-true-tenth-linear-leader-drop-degree-three-projection-selector"
P2SLUG = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-off-marker-true-tenth-linear-leader-drop-receipt-only-scale-contraction-selector"
PARTS = [["def d5(X):\n","def encode(p):\n",2247,"80a3966b6e6f1e489e3f992be3fba1597993b4f155aab7739e13023f689f5cd9"],["class Cubic:\n","def data(fl):\n",2447,"414f25e9d1f9ed9c52e1288a79e949f400b39e7fc1801e565a04004cdb88ae72"],["def data(fl):\n","    beta = h*c+2*d\n",2638,"9a9a5da1057d8c43af5740e06c09c53d0f53756678b85dd5ebb336437c29a320"]]
SOURCE_BYTES = 256*1024
OUT_BYTES = 256*1024
ZIP_CAP = 192*1024
FORMAT = "zlib+base64 of ascending signed lowercase hex, one coefficient per LF"
BITS = 16384
PROD = 256
R_HASH = "5d30216e720ee6fcd04d57e85622c91ef317fe7e6d9e6150962682d4ef7235e8"
A_HASH = "356d9d8c937c5cda35672d2db1fb6365b63fe68eef2b0ddff5a7aaa0c552c5f0"
OLD_SCOPE = "real separated off-marker RANK-TWO old square, new true linear tenth only"
RET = "    return (C,Z,X,r,t,A,b,h,qh,jh,vh,v,c,d,TT,Dm,Dn,Jn,Znum,phi,La,P0,P1,P2,p2)\n"


def need(test, why):
    if not test:
        raise ValueError(why)


def log(msg):
    print("linear-drop-dual-head:",msg,file=sys.stderr,flush=True)


def read(path):
    with path.open("rb") as f:
        data = f.read(SOURCE_BYTES+1)
    need(len(data) <= SOURCE_BYTES,"fixed source byte cap: " + path.name)
    return data


def auth():
    here = Path(__file__).resolve().parent
    data = read(here/"PINNED.tsv")
    need(sha256(data).hexdigest() == PIN_SHA,"fixed input ledger")
    entries = [a.split("\t") for a in data.decode("utf-8").splitlines()]
    need(len(entries) == PIN_COUNT and len({tuple(a) for a in entries}) == PIN_COUNT,
         "fixed pin count")
    out = {}
    names = {(P1SLUG,"replay.py"),(P1SLUG,"receipt.json"),(P2SLUG,"receipt.json")}
    for h,p in entries:
        xs = Path(p).parts
        need(len(xs) == 4 and xs[:2] == ("ai-generated","research")
             and all(x not in ("",".","..") for x in xs),"fixed sibling source")
        b = read(here.parent.joinpath(*xs[2:]))
        need(sha256(b).hexdigest() == h,"exact input bytes: " + p)
        if xs[2:] in names:
            need(xs[2:] not in out,"unique active input")
            out[xs[2:]] = b
    need(out.keys() == names,"all three active inputs")
    return out[P1SLUG,"replay.py"], loads(out[P1SLUG,"receipt.json"]), loads(out[P2SLUG,"receipt.json"])


def extract(raw):
    out = []
    for a,b,n,h in PARTS:
        a,b = a.encode("ascii"),b.encode("ascii")
        need(raw.count(a) == raw.count(b) == 1,"unique fixed slice markers")
        l = raw.index(a)
        r = raw.index(b,l+1)
        frag = raw[l:r]
        need(len(frag) == n and sha256(frag).hexdigest() == h,"exact isolated coefficient slice")
        out.append(frag)
    env = {"need":need,"BITS":BITS,"M_TERMS":5000,"MUL_CAP":PROD,"NORM_T":600}
    exec(compile(b"".join(out)+RET.encode("ascii"),"<fixed integer-coefficient slice>","exec"),env)
    need(set(("data","Cubic","exact_u","exact_m","prim","mcap","slice_m","rcoeff","d5")).issubset(env),
         "complete exact coefficient kernel")
    return env


def encode(p):
    return ("\n".join(format(int(a),"x") for a in p.coeffs())+"\n").encode("ascii")


def meta(p):
    b = encode(p)
    return {"degree":p.degree(),"height_bits":abs(int(p.height_bits())),
            "sha256":sha256(b).hexdigest(),"wire_bytes":len(b)}


def primitive(p):
    return bool(p) and p.content() == 1 and p.leading_coefficient() > 0


def decode(Z,raw,n,d,expected,info):
    nmeta = (info["wire_bytes"],info["degree"],info["sha256"])
    need(nmeta == (n,d,expected) and len(raw) == n
         and sha256(raw).hexdigest() == expected,"canonical exact coefficient wire")
    txt = raw.decode("ascii").split("\n")
    need(len(txt) == d+2 and txt[-1] == "","fixed coefficient count")
    a = []
    for x in txt[:-1]:
        need(1 <= len(x) <= 1025,"bounded input coefficient")
        y = int(x,16)
        need(format(y,"x") == x and y.bit_length() <= 4096,"canonical signed hex coefficient")
        a.append(y)
    p = Z(a)
    need(primitive(p) and p.degree() == d and encode(p) == raw
         and abs(int(p.height_bits())) == info["height_bits"],"degree/height/signed primitive")
    return p


def parent_inputs(Z,P1,P2):
    need(P1["scope"] == P2["original_scope"] == OLD_SCOPE
         and P1["padded_r_degree"] == 51
         and P1["auxiliary_t_denominators"] == []
         and P2["status"] == "NECESSARY SUPPORT ONLY"
         and P2["coeff_content"]["identity"] == "t^2*D5(2t)*Q_t^4"
         and [q["removed"]["degree"] for q in P2["guard_removal_blocks"]] == [32,0,0,432],
         "exact parent support history")
    cs = P2["remaining_capsule"]
    need(cs["format"] == FORMAT and len(cs["data"]) <= ZIP_CAP,"fixed remaining support wire")
    de = decompressobj()
    b = de.decompress(b64decode(cs["data"],validate=True),118116)
    need(len(b) == 118115 and de.eof and not de.unconsumed_tail
         and not de.unused_data,"one authenticated bounded zlib frame")
    R = decode(Z,b,118115,455,R_HASH,P2["remaining"])
    a = decode(Z,P1["alpha3_hex_ascending"].encode("ascii"),
               118,13,A_HASH,P1["alpha3_primitive"])
    return R,a


def pack_R(out,p):
    out["remaining"] = meta(p)
    raw = encode(p)
    need(len(raw) <= 1024*1024,"fixed remaining coefficient size")
    s = b64encode(compress(raw,6)).decode("ascii")
    if len(s) <= ZIP_CAP:
        out["remaining_capsule"] = {"format":FORMAT,"data":s}
    return out


def run(fl,old,obs1,obs2):
    ns = extract(old)
    (C,Z,X,r,t,A,b,h,qh,jh,vh,v,c,d,T,Dm,Dn,Jn,Znum,phi,La,P0,P1,P2,p2) = ns["data"](fl)
    mcap,slice_m,rcoeff = ns["mcap"],ns["slice_m"],ns["rcoeff"]
    exact,prim,d5 = ns["exact_u"],ns["prim"],ns["d5"]
    R,pa = parent_inputs(Z,obs1,obs2)
    cu = ns["Cubic"](Z,p2)
    a,ac = prim(Z,cu.alpha)
    need(a == pa and ac == int(obs1["alpha3_integer_scale"],16),"exact parent cubic leader")
    tu = Z([0,1])
    btu = 528*tu**4-528*tu**3+180*tu*tu-24*tu+1
    need(R.gcd(a).degree() == 0 and R.gcd(tu*d5(tu)*d5(2*tu)*btu).degree() == 0,
         "all phase-2 protective factors disjoint from remaining support")
    ap = cu.powers(12)
    dx = X-2
    Ma = 4*phi*(X-1)-5*v*c*qh*dx
    Ig = 15*A*r*v*jh*T+Dn*La
    Gg = Jn*La
    Ip = 20*Dm*(c*X*Znum-v*T)+Dn*Ma
    Gp = 20*Dm*vh*c*X*X+Jn*Ma
    for H, label in ((Ig,"I_g"),(Gg,"G_g"),(Ip,"I_plus"),(Gp,"G_plus")):
        mcap(H,2,6,18,label)
    need(Znum*Gp-vh*X*Ip == T*(20*Dm*v*vh*X-4*h*Ma),
         "unscaled polynomial plus T-head identity")
    need(Ig*Gp-Gg*Ip == 320*A*r*h*c*jh*T*(P0+P1*X+P2*X*X),
         "full original cross, common scales and sign before specializing")
    def hom(H,dr,dt,label):
        h0,h1,h2 = slice_m(C,H,0,2)
        return mcap(h0*P1*P1-h1*P0*P1+h2*P0*P0,0,dr,dt,label)
    T_at = hom(T,9,35,"actual T at literal linear clock")
    vT = cu.reduce_hom(rcoeff(Z,T_at,9,35),ap)
    out = {"scope":OLD_SCOPE,"input_support":meta(R),
           "T_receiver_u_remainders":[meta(x) for x in vT],
           "untouched":obs2["untouched"]}
    if all(not x for x in vT):
        ci = gcd(*(int(a) for a in P2.coeffs()))
        need(ci > 0,"nonzero literal P2 integer content")
        mdiv = ns["exact_m"]
        PP = mdiv(P2,C.constant(ci),"primitive full two-variable P2")
        Qg = mdiv(T_at,PP,"global polynomial division of T at the true linear receiver")
        out["T_receiver_status"] = "global multiply-back verified"
        out["T_receiver_global_quotient_degrees"] = ns["mdeg"](Qg)
        out["status"] = "EMPTY: P2 divides the genuine T at the new linear receiver"
        out["native_t_products"] = cu.products
        return pack_R(out,Z([1]))
    out["T_receiver_status"] = "generic nonzero only, no t-fibre was removed"
    log("literal two-head identities and generic T at the receiver verified")
    ap2 = cu.mul(ap[12],ap[12])
    def hp(H,label):
        rr = rcoeff(Z,hom(H,12,44,label),12,44)
        rr = rr+(cu.zero,)*(13-len(rr))
        v = cu.reduce_hom(rr,ap)
        if all(not p for p in v):
            return None,{"status":"identically zero linear-function coordinate",
                         "u_remainders":[meta(x) for x in v]}
        norm = cu.norm(v)
        need(norm and norm.degree() <= 600 and abs(int(norm.height_bits())) <= BITS,
             "nonzero field norm of actual coordinate")
        P = exact(norm,ap2,"padded head resultant with exact alpha^24")
        need(bool(P) and P.degree() <= 288,"exact head-resultant cap")
        pp,ii = prim(Z,P)
        return pp,{"status":"nonzero","norm":meta(norm),"padded_resultant":meta(pp),
                   "integer_scale":format(ii,"x"),"r_padding":12,
                   "u_remainders":[meta(x) for x in v]}
    ng,og = hp(Ig,"first I at literal linear clock")
    np,op = hp(Ip,"plus I at literal linear clock")
    out["head_resultants"] = {"first":og,"plus":op}
    out["native_t_products"] = cu.products
    if ng is None or np is None:
        out["status"] = "OPEN: selected function-field head coordinate identically zero"
        return pack_R(out,R)
    log("two padded head projections formed and exactly divided")
    common = ng.gcd(np)
    ug,up = exact(ng,common,"first coprime head support"),exact(np,common,"plus coprime head support")
    need(ug.gcd(up).degree() == 0,"true coprime ratio after common gcd")
    gg = ug*ug
    need(gg.degree() <= 576 and abs(int(gg.height_bits())) <= BITS,"squared denominator cap")
    cut = R.gcd(gg)
    live = exact(R,cut,"both original square projections")
    tail = exact(gg,cut,"exact denominator clipping")
    need(tail.gcd(R).degree() == 0,"no unsupported negative valuation on the phase-2 support")
    need(live*cut == R and cut*tail == gg and primitive(live)
         and live.degree()+cut.degree() == 455,"complete residual multiply-back")
    rad = exact(cut,cut.gcd(cut.derivative()),"squarefree removed part")
    overlap = rad.gcd(live)
    gone = exact(rad,overlap,"entirely removed geometric support")
    out["common_head_resultant"] = meta(common)
    out["coprime_ratio_denominator"] = meta(ug)
    out["coprime_ratio_numerator"] = meta(up)
    out["removed_counting_multiplicity"] = meta(cut)
    out["removed_support_degree_before_overlap"] = rad.degree()
    out["removed_support_overlap_with_retained_degree"] = overlap.degree()
    out["entirely_removed_geometric_support_degree"] = gone.degree()
    out["status"] = "NECESSARY SUPPORT ONLY" if live.degree() else "EMPTY IN STATED SCOPE"
    return pack_R(out,live)


def timeout(_a,_b):
    raise TimeoutError("fixed cap; no verified contraction")


def main():
    need(len(sys.argv) == 1 and __debug__,"one held exact two-head target")
    setrlimit(RLIMIT_CPU,(23,26))
    setrlimit(RLIMIT_AS,(512*2**20,512*2**20))
    signal(SIGALRM,timeout)
    alarm(31)
    raw,P1,P2 = auth()
    import flint
    need(flint.__version__ == "0.9.0","fixed exact FLINT interface")
    log("canonical input bytes verified")
    result = run(flint,raw,P1,P2)
    out = dumps(result,separators=(",",":"),sort_keys=True)
    need(len(out.encode("utf-8"))+1 <= OUT_BYTES,"fixed bounded output")
    print(out,flush=True)
    alarm(0)


if __name__ == "__main__":
    main()
