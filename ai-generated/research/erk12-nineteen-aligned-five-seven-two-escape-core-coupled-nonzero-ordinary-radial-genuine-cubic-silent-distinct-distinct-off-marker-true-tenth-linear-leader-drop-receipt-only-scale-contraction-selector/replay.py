"""Held receipt-only exact exceptional-fibre and paid-scale support contraction."""
from base64 import b64decode, b64encode
from hashlib import sha256
from json import dumps, loads
from pathlib import Path
from resource import RLIMIT_AS, RLIMIT_CPU, setrlimit
from signal import SIGALRM, alarm, signal
import sys
from zlib import compress, decompressobj

PIN_SHA = "f5df749781e3cec2dd63ed767f672fe7905fbfc997e2219d63c2a732bbacaee6"
PIN_COUNT = 7
SOURCE_BYTES = 256 * 1024
OUT_BYTES = 512 * 1024
CAPSULE_BYTES = 448 * 1024
HEIGHT = 4096
PARENT_SLUG = "erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-off-marker-true-tenth-linear-leader-drop-degree-three-projection-selector"
FORMAT = "zlib+base64 of ascending signed lowercase hex, one coefficient per LF"
EXPECTED = {
    "alpha3_primitive": (13,118,"356d9d8c937c5cda35672d2db1fb6365b63fe68eef2b0ddff5a7aaa0c552c5f0"),
    "S_content_primitive": (23,255,"6e64b8023750a97eddfa80b086eb18104ce2cd64947e491106069e36c7ebf147"),
    "resultant_primitive": (919,413023,"50a2c20b6c5f61d59656c39a21c04cb682df1a66e612a90417728e6f3a84d849"),
}


def need(test, why):
    if not test:
        raise ValueError(why)


def read(path):
    with path.open("rb") as f:
        data = f.read(SOURCE_BYTES+1)
    need(len(data) <= SOURCE_BYTES, "fixed source byte cap: " + path.name)
    return data


def auth():
    here = Path(__file__).resolve().parent
    pin = read(here/"PINNED.tsv")
    need(sha256(pin).hexdigest() == PIN_SHA, "canonical source-pin ledger")
    lines = [a.split("\t") for a in pin.decode("utf-8").splitlines()]
    need(len(lines) == PIN_COUNT and len({tuple(a) for a in lines}) == PIN_COUNT,
         "fixed source-pin count")
    payload = None
    for h,s in lines:
        p = Path(s).parts
        need(len(p) == 4 and p[:2] == ("ai-generated","research")
             and all(v not in ("",".","..") for v in p), "canonical sibling pin")
        b = read(here.parent.joinpath(*p[2:]))
        need(sha256(b).hexdigest() == h, "exact input bytes: " + s)
        if p[2:] == (PARENT_SLUG,"receipt.json"):
            need(payload is None, "single parent receipt")
            payload = b
    need(payload is not None,"authenticated parent receipt")
    return loads(payload)


def log(what):
    print("linear-drop-support:",what,file=sys.stderr,flush=True)


def encode(p):
    return ("\n".join(format(int(x),"x") for x in p.coeffs())+"\n").encode("ascii")


def meta(p):
    wire = encode(p)
    return {"degree":p.degree(),"height_bits":abs(int(p.height_bits())),
            "wire_bytes":len(wire),"sha256":sha256(wire).hexdigest()}


def bounded(p, label):
    need(0 <= p.degree() <= 919 and abs(int(p.height_bits())) <= HEIGHT,
         "degree/height cap: " + label)
    return p


def div(a,b,label):
    need(bool(b),"nonzero exact divisor: " + label)
    q,r = divmod(a,b)
    need(not r and q*b == a,"exact quotient multiply-back: " + label)
    return bounded(q,label)


def primitive(p):
    return bool(p) and p.content() == 1 and p.leading_coefficient() > 0


def unpack(Z, raw, P, key):
    d,n,h = EXPECTED[key]
    e = P[key]
    need(isinstance(raw,bytes) and len(raw) == n == e["wire_bytes"]
         and sha256(raw).hexdigest() == h == e["sha256"] and e["degree"] == d,
         "exact ascending wire: " + key)
    text = raw.decode("ascii").split("\n")
    need(len(text) == d+2 and text[-1] == "", "complete coefficient count")
    a = []
    for x in text[:-1]:
        need(1 <= len(x) <= 1025, "integer hex field cap")
        y = int(x,16)
        need(x == format(y,"x") and y.bit_length() <= HEIGHT, "canonical signed hex")
        a.append(y)
    p = bounded(Z(a),key)
    need(p.degree() == d and primitive(p) and encode(p) == raw
         and abs(int(p.height_bits())) == e["height_bits"], "degree, scale and height: " + key)
    return p


def unpack_parent(Z, P):
    need(P["status"] == "COMPLETE projection only; retained supports necessary, no lifts"
         and P["scope"] == "real separated off-marker RANK-TWO old square, new true linear tenth only"
         and P["padded_r_degree"] == 51
         and P["alpha_denominator_power"] == 102
         and P["auxiliary_t_denominators"] == []
         and P["necessary_scale_union"] ==
             ["alpha3_primitive","S_content_primitive","resultant_primitive"],
         "canonical phase-1 status and exact scope")
    c = P["resultant_capsule"]
    need(c["format"] == FORMAT and isinstance(c["data"],str)
         and len(c["data"]) <= CAPSULE_BYTES,"fixed compressed parent wire")
    zipped = b64decode(c["data"],validate=True)
    de = decompressobj()
    lim = EXPECTED["resultant_primitive"][1]
    res = de.decompress(zipped,lim+1)
    need(len(res) == lim and de.eof and not de.unconsumed_tail
         and not de.unused_data, "one complete size-bounded zlib frame")
    alpha = unpack(Z,P["alpha3_hex_ascending"].encode("ascii"),P,"alpha3_primitive")
    cs = unpack(Z,P["S_content_hex_ascending"].encode("ascii"),P,"S_content_primitive")
    R = unpack(Z,res,P,"resultant_primitive")
    for name in ("alpha3_integer_scale","S_content_integer_scale","resultant_integer_scale"):
        x = P[name]
        need(isinstance(x,str) and 0 < len(x) < 384 and int(x,16)
             and format(int(x,16),"x") == x, "nonzero original scale: " + name)
    return alpha,cs,R


def d5(T):
    return 132*T**5-330*T**4+300*T**3-120*T*T+20*T-1


def strip(Z, R, guard, name):
    g = bounded(R.gcd(guard),"initial guard gcd")
    if not g.degree():
        return R,Z([1]),[]
    need(primitive(g),"primitive signed first common factor")
    div(guard,g,"first common factor divides guard")
    live = div(R,g,"first exact removal")
    off = g
    rounds = [g.degree()]
    for i in range(11):
        cut = bounded(live.gcd(off),"doubling support gcd")
        if not cut.degree():
            break
        need(i < 10 and primitive(cut),"bounded exact multiplicity doubling")
        div(off,cut,"next removals supported on first guard")
        live = div(live,cut,"remove additional supported multiplicity")
        off = bounded(off*cut,"accumulated removal")
        rounds.append(cut.degree())
    else:
        need(False,"multiplicity loop did not terminate")
    need(live*off == R and live.gcd(guard).degree() == 0
         and off.degree() == sum(rounds)
         and primitive(live) and primitive(off),"exact stripped decomposition: " + name)
    return live,off,rounds


def run(Z,P):
    alpha,cs,R = unpack_parent(Z,P)
    log("authenticated and decoded the three inert parent wires")
    t = Z([0,1])
    A, B = d5(2*t), d5(t)
    Q = 528*t**4-528*t**3+180*t*t-24*t+1
    need((A.degree(),B.degree(),Q.degree()) == (5,5,4),"literal paid pure scales")
    need(cs == t*t*A*Q**4,"exact S coefficient-content guard multiply-back")
    aR,ac,cR = alpha.gcd(R),alpha.gcd(cs),cs.gcd(R)
    need((aR.degree(),ac.degree(),cR.degree()) == (0,0,18)
         and (P["alpha_resultant_overlap_degree"],P["alpha_S_content_overlap_degree"],
              P["S_content_resultant_overlap_degree"]) == (0,0,18),
         "alpha and content support agreements at the actual parent projection")
    log("pure coefficient content is protective and all alpha=0 fibres are empty")
    live,removed = R,Z([1])
    blocks = []
    for name,G in (("t",t),("D5(2t)",A),("D5(t)",B),("Q_t",Q)):
        before = live
        live,off,steps = strip(Z,before,G,name)
        removed = bounded(removed*off,"joint actual guard factor")
        blocks.append({"owner":name,"removed":meta(off),"degree_steps":steps})
        log(name + ": removed " + str(off.degree()) + " counting multiplicity")
    need(live*removed == R and live.degree()+removed.degree() == R.degree()
         and live.gcd(t*A*B*Q).degree() == 0 and live.gcd(alpha).degree() == 0,
         "whole paid pure-scale contraction multiply-back")
    out = {
        "original_scope": P["scope"],
        "status": "NECESSARY SUPPORT ONLY" if live.degree() else "EMPTY IN STATED SCOPE",
        "raw_projection": meta(R),
        "coeff_content": {"degree":cs.degree(),"identity":"t^2*D5(2t)*Q_t^4",
                          "support":"excluded by actual nonzero pure-scale guards"},
        "alpha3": {"degree":alpha.degree(),"gcd_degrees_with_R_and_content":[0,0],
                   "support":"excluded by padded resultant at every finite r"},
        "guard_removal_blocks": blocks,
        "total_removed": meta(removed),
        "remaining": meta(live),
        "factorization_and_real_roots": "not attempted",
        "retained_physical_needs": [
            "true real r and old Q/T strict positive discriminants",
            "exact older scalar/label guards, nonsingular old square, actual new linear receiver",
            "other original moment/upper-row constraints"
        ],
        "untouched": P["untouched"],
    }
    raw = encode(live)
    if len(raw) <= 1024*1024:
        b64 = b64encode(compress(raw,6)).decode("ascii")
        if len(b64) <= CAPSULE_BYTES:
            out["remaining_capsule"] = {"format":FORMAT,"data":b64}
    return out


def timeout(_a,_b):
    raise TimeoutError("fixed wall cap; no validated phase-2 result")


def main():
    need(len(sys.argv) == 1 and __debug__,"single fixed receipt-only run")
    setrlimit(RLIMIT_CPU,(23,26))
    setrlimit(RLIMIT_AS,(384*2**20,384*2**20))
    signal(SIGALRM,timeout)
    alarm(30)
    P = auth()
    import flint
    need(flint.__version__ == "0.9.0","fixed exact FLINT version")
    result = run(flint.fmpz_poly,P)
    out = dumps(result,separators=(",",":"),sort_keys=True)
    need(len(out.encode("utf-8"))+1 <= OUT_BYTES,"capped exact result")
    print(out,flush=True)
    alarm(0)


if __name__ == "__main__":
    main()
