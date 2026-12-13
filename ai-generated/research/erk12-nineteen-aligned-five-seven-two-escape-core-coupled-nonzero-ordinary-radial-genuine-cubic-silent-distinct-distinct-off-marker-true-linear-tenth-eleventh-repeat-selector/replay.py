"""Held one norm for exactly physical X11 = X10 on the true linear tenth chart."""
from base64 import b64decode, b64encode
from hashlib import sha256
from json import loads, dumps
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit
from signal import SIGALRM, alarm, signal
import sys
from zlib import compress, decompressobj

PIN_SHA = "336653e1a1076f29cb71437f5f02f306427953e6c74c30c8da13429fad277356"
PIN_COUNT = 17
P1SLUG = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-off-marker-true-tenth-linear-leader-drop-degree-three-projection-selector"
P3SLUG = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-off-marker-true-tenth-linear-leader-drop-two-head-norm-selector"
PARTS = [["def d5(X):\n","def encode(p):\n",2247,"80a3966b6e6f1e489e3f992be3fba1597993b4f155aab7739e13023f689f5cd9"],["class Cubic:\n","def data(fl):\n",2447,"414f25e9d1f9ed9c52e1288a79e949f400b39e7fc1801e565a04004cdb88ae72"],["def data(fl):\n","    beta = h*c+2*d\n",2638,"9a9a5da1057d8c43af5740e06c09c53d0f53756678b85dd5ebb336437c29a320"]]
HEAD = ["    dx = X-2\n","    for H, label in ((Ig,",156,"d2f72b9e4f49d5e9417a6eb0654f7c86a012f1abb791fef69a0c42e153b4e4b1"]
READ_CAP = 256*1024
OUT_CAP = 256*1024
ZIP_CAP = 192*1024
FORMAT = "zlib+base64 of ascending signed lowercase hex, one coefficient per LF"
R_HASH = "4a902f3a08804b58803a034351217b17f06d37ee7650a308bfe1fbe86f1ce698"
A_HASH = "356d9d8c937c5cda35672d2db1fb6365b63fe68eef2b0ddff5a7aaa0c552c5f0"
SCOPE = "real separated off-marker RANK-TWO old square, new true linear tenth only"
EXPORT = "    return (C,Z,X,r,t,A,b,h,qh,jh,vh,v,c,d,TT,Dm,Dn,Jn,Znum,phi,La,N0,Xina,P0,P1,P2,p2)\n"
HSTART = "def head(X,r,A,b,h,qh,jh,vh,v,c,d,T,Dm,Dn,Jn,Znum,phi,La):\n"
HEXPORT = "    return Ig,Ip\n"


def need(ok, why):
    if not ok:
        raise ValueError(why)


def log(what):
    print("linear-tenth-eleventh-repeat:",what,file=sys.stderr,flush=True)


def read(path):
    with path.open("rb") as f:
        b = f.read(READ_CAP+1)
    need(len(b)<=READ_CAP,"fixed input byte cap: " + path.name)
    return b


def auth():
    here = Path(__file__).resolve().parent
    pins = read(here/"PINNED.tsv")
    need(sha256(pins).hexdigest() == PIN_SHA,"canonical parent ledger")
    rows = [l.split("\t") for l in pins.decode("utf-8").splitlines()]
    need(len(rows) == PIN_COUNT and len({tuple(l) for l in rows}) == PIN_COUNT,"fixed pin count")
    active = {(P1SLUG,"replay.py"),(P1SLUG,"receipt.json"),
              (P3SLUG,"replay.py"),(P3SLUG,"receipt.json")}
    out = {}
    for h,p in rows:
        x = Path(p).parts
        need(len(x)==4 and x[:2]==("ai-generated","research")
             and all(y not in ("",".","..") for y in x),"canonical sibling source")
        b = read(here.parent.joinpath(*x[2:]))
        need(sha256(b).hexdigest()==h,"exact source bytes: "+p)
        if x[2:] in active:
            need(x[2:] not in out,"fixed active input")
            out[x[2:]] = b
    need(out.keys()==active,"all four active sources")
    return (out[P1SLUG,"replay.py"],out[P3SLUG,"replay.py"],
            loads(out[P1SLUG,"receipt.json"]),loads(out[P3SLUG,"receipt.json"]))


def fragment(raw, spec):
    a,b,n,h = spec
    a,b = a.encode("ascii"),b.encode("ascii")
    need(raw.count(a)==raw.count(b)==1,"unique slice boundaries")
    i = raw.index(a)
    j = raw.index(b,i+1)
    out = raw[i:j]
    need(len(out)==n and sha256(out).hexdigest()==h,"fixed exact slice bytes")
    return out


def kernel(old,head):
    env = {"need":need,"BITS":16384,"M_TERMS":6000,"MUL_CAP":144,"NORM_T":807}
    b = b"".join(fragment(old,s) for s in PARTS)+EXPORT.encode("ascii")
    b += HSTART.encode("ascii")+fragment(head,HEAD)+HEXPORT.encode("ascii")
    exec(compile(b,"<fixed low-degree input slices only>","exec"),env)
    need(set(("data","head","exact_u","prim","Cubic","rcoeff","mcap","slice_m")).issubset(env),
         "complete isolated coefficient exports")
    return env


def encode(p):
    return ("\n".join(format(int(x),"x") for x in p.coeffs())+"\n").encode("ascii")


def meta(p):
    b = encode(p)
    return {"degree":p.degree(),"height_bits":abs(int(p.height_bits())),
            "wire_bytes":len(b),"sha256":sha256(b).hexdigest()}


def prim_positive(p):
    return bool(p) and p.leading_coefficient()>0 and p.content()==1


def decode(Z,raw,deg,n,digest,info):
    need((info["degree"],info["wire_bytes"],info["sha256"]) == (deg,n,digest)
         and len(raw) == n and sha256(raw).hexdigest() == digest,"exact normalized input wire")
    a = raw.decode("ascii").split("\n")
    need(len(a)==deg+2 and a[-1]=="","complete ascending coefficient list")
    v = []
    for s in a[:-1]:
        need(1<=len(s)<=1025,"hex input cap")
        z = int(s,16)
        need(z.bit_length()<=4096 and format(z,"x")==s,"canonical signed hex")
        v.append(z)
    p = Z(v)
    need(prim_positive(p) and p.degree()==deg and encode(p)==raw
         and abs(int(p.height_bits()))==info["height_bits"],"constant scale and height match")
    return p


def parent(Z,P,Q):
    need(P["scope"]==Q["scope"]==SCOPE and P["padded_r_degree"]==51
         and P["auxiliary_t_denominators"]==[]
         and Q["status"]=="NECESSARY SUPPORT ONLY"
         and Q["input_support"]["degree"]==455
         and Q["removed_counting_multiplicity"]["degree"]==42
         and Q["entirely_removed_geometric_support_degree"]==21,
         "original support ownership, no widened branch")
    f = Q["remaining_capsule"]
    need(f["format"]==FORMAT and isinstance(f["data"],str) and len(f["data"])<=ZIP_CAP,
         "fixed prior capsule")
    dz = decompressobj()
    raw = dz.decompress(b64decode(f["data"],validate=True),97431)
    need(len(raw)==97430 and dz.eof and not dz.unconsumed_tail and not dz.unused_data,
         "exact bounded compression frame")
    R = decode(Z,raw,413,97430,R_HASH,Q["remaining"])
    a = decode(Z,P["alpha3_hex_ascending"].encode("ascii"),13,118,A_HASH,P["alpha3_primitive"])
    return R,a


def attach_wire(out,R):
    out["necessary_repeat_support"] = meta(R)
    raw = encode(R)
    need(len(raw)<=1024*1024,"bounded repeat-support wire")
    v = b64encode(compress(raw,6)).decode("ascii")
    if len(v)<=ZIP_CAP:
        out["necessary_repeat_capsule"] = {"format":FORMAT,"data":v}
    return out


def run(fl,old,head,P,Q):
    k = kernel(old,head)
    (C,Z,X,r,t,A,b,h,qh,jh,vh,v,c,d,TT,Dm,Dn,Jn,Znum,phi,La,
     N0,Xina,P0,P1,P2,p2) = k["data"](fl)
    Ig,Ip = k["head"](X,r,A,b,h,qh,jh,vh,v,c,d,TT,Dm,Dn,Jn,Znum,phi,La)
    mcap,slice_m,rcoeff,exact,prim = (k[n] for n in ("mcap","slice_m","rcoeff","exact_u","prim"))
    x0,x1 = slice_m(C,Xina,0,1)
    l0,l1 = slice_m(C,La,0,1)
    need(r*b*x0*P1 == (N0*l0-b*x0+r*b*x1)*P0,
         "literal linear receiver slope: exact full coefficient identity")
    Lin = mcap(N0*l0-b*x0-r*b*l1,0,4,17,"linear-receiver moment scalar")
    H = mcap(4*r*b*phi*Ig+Lin*Ip,2,10,35,"scaled actual eleventh I")
    a0,a1,a2 = slice_m(C,H,0,2)
    E = mcap(a0*P1*P1-a1*P0*P1+a2*P0*P0,0,16,61,"one genuine repeat equation")
    log("original moment coefficient and homogeneous repeat read formed")
    R,alpha_in = parent(Z,P,Q)
    cu = k["Cubic"](Z,p2)
    alpha,a_scale = prim(Z,cu.alpha)
    need(alpha==alpha_in and a_scale==int(P["alpha3_integer_scale"],16)
         and R.gcd(alpha).degree()==0,"fixed cubic scale, actual alpha earlier paid")
    ap = cu.powers(16)
    coeffs = rcoeff(Z,E,16,61)
    coeffs = coeffs+(cu.zero,)*(17-len(coeffs))
    rem = cu.reduce_hom(coeffs,ap)
    out = {"scope":SCOPE,"tested_only":"true physical X11=X10",
           "parent_support":meta(R),"E_polynomial_X_r_t_degrees":k["mdeg"](E),
           "E_u_remainders":[meta(p) for p in rem],
           "untouched":["all genuinely new X11","other old-label X11 repeats",
                        "true Q/T tenth repeats","genuine quadratic tenth remainder"]}
    if all(not p for p in rem):
        out["status"] = "OPEN: repeat equation identically zero on the cubic"
        out["native_t_products"] = cu.products
        return attach_wire(out,R)
    N = cu.norm(rem)
    need(N and N.degree()<=807 and abs(int(N.height_bits()))<=16384,"true nonzero native norm")
    D = exact(N,cu.mul(ap[16],ap[16]),"E norm divided by alpha^32")
    need(D and D.degree()<=391,"exact padded resultant cap")
    F,sF = prim(Z,D)
    G = R.gcd(F)
    need(prim_positive(G),"primitive common repeat support")
    exact(R,G,"old support divide-back")
    exact(F,G,"original repeat projection divide-back")
    out["status"] = "REPEAT SUPPORT ONLY" if G.degree() else "EMPTY: true X11=X10 in stated chart"
    out["E_norm"] = meta(N)
    out["E_padded_resultant"] = meta(F)
    out["E_resultant_integer_scale"] = format(sF,"x")
    out["native_t_products"] = cu.products
    return attach_wire(out,G)


def timeout(_a,_b):
    raise TimeoutError("fixed cap; no verified repeat outcome")


def main():
    need(len(sys.argv)==1 and __debug__,"fixed single repeat gate")
    setrlimit(RLIMIT_CPU,(20,23))
    setrlimit(RLIMIT_AS,(512*2**20,512*2**20))
    signal(SIGALRM,timeout)
    alarm(28)
    old,head,P,Q=auth()
    import flint
    need(flint.__version__=="0.9.0","fixed exact FLINT interface")
    log("all canonical input bytes authenticated")
    result=run(flint,old,head,P,Q)
    out=dumps(result,separators=(",",":"),sort_keys=True)
    need(len(out.encode("utf-8"))+1<=OUT_CAP,"fixed receipt byte cap")
    print(out,flush=True)
    alarm(0)


if __name__=="__main__":
    main()
