#!/usr/bin/env python3
"""One W=0 r2 linear input bank: A=3D−P1 and Gamma29. No products of tapes."""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
LEAF = NS+"W0R2FactorBankData.lean"
SEL = "w0-r2-linear-factor-bank"
HELPER = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/exact-w0-c2b.py"
HELPER_SHA = "dc165890327a49cb2fc066a845a5d0ad2cd421864207e4ec04cf95052e8bfab9"
HELPER_RECEIPT = "ai-generated/research/sdirk8-w0-c2b-native-coordinate/receipt.json"
HELPER_RECEIPT_SHA = "9103a721cf8b5315138be0dd201179d783ae43ecd2270af63fe149c8cc4775f4"
PINS = {
    NS+"W0R2FactorTapes": "41a3c9895ed627aa8dad7125260a3c3188a528f93812467708a80ab34d63415c",
    NS+"W0PaidBank": "56ea9243a3a9735f791fa67da6b50f77cc105e4bc7ba4684d360d9265b5e243e",
    NS+"W0TapeInput": "94477cb7401250b8d25dc579d853f9bf102ab4ea5baa06c159a89c50c8ecc690",
    NS+"JetLiteral": "90f0382645f74390804ad3a45af35cfb3809493e68dbc3db3817ad6f33d1578e",
    NS+"W0Cube": "57a0aba3039ac37bb498cd180dc682f83534075b00ca0e8eeb7d27fff18c812b",
    NS+"W0Power4": "68927236590d83503b5d31523800c210d6bda96444da7472423fe2a09bbdc8cd",
    NS+"W0Power5": "3e7641675adb43e7c0de73929c2e21f269cc24d181bc9fcb985a41e5050ffaa2",
    NS+"W0Power6": "35fe21de17849896179610a7c3d00ced1b311b7c0f205cde74c3a30fd1640f22",
    NS+"SharedExteriorPowers": "5d870a8f3b73908c57993503d1e7a93b72bc5f8a852517329ec2a8d86ffc914f",
}
D_EXPECTED = 449821627807829572516
N = 29
CAPS = {"input_file_bytes":65536,"input_total_bytes":229376,"output_total_bytes":40960,
        "scalar_products":1295,"packed_products":0,"exact_divisions":72,
        "scalar_bits":700,"packed_bits":0}
POWER = ((3,"Cube",121),(4,"Power4",138),(5,"Power5",156),(6,"Power6",174))


def need(ok,why):
    if not ok:
        raise SystemExit(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def pin(path,h):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size<=CAPS["input_file_bytes"],
         f"bad immutable input {path}")
    raw = path.read_bytes()
    need(len(raw)<=CAPS["input_file_bytes"] and sha(raw)==h, f"input mismatch {path}")
    return raw


def links(B,f):
    before = B["before"]
    s = f[NS+"W0R2FactorTapes"]
    need(before(s,"def quadraticR2AffineTape (D : ℤ) (p : QuadraticTimeTapes) : QuadraticTimeTapes :=",
                "def quadraticR2GuardTape")==
         "letc:QuadraticTimeTapes:=![[3*D],[],[],[]]funj=>sub(cj)(pj)" and
         before(s,"def quadraticR2GuardTape (D : ℤ) (p : Fin 6→QuadraticTimeTapes) : QuadraticTimeTapes :=",
                "theorem quadratic_r2_affine_read")==
         "funj=>sub(add(sub(p5j)(scale(4*D)(p4j)))(scale(5*D^2)(p3j)))(scale(2*D^3)(p2j))",
         "wrong symbolic affine or Gamma signs")
    need(before(s,"def quadraticW0R2AffineTape : QuadraticTimeTapes :=","def quadraticW0R2GuardTape")==
         "quadraticR2AffineTape(quadraticW0Den:ℤ)quadraticW0Tape" and
         before(s,"def quadraticW0R2GuardTape (width : ℕ) : QuadraticTimeTapes :=",
                "theorem quadratic_w0_r2_affine_read")==
         "quadraticR2GuardTape(quadraticW0Den:ℤ)(funi=>quadraticTapePrefixwidth(quadraticW0PaidRemaindersi))",
         "wrong canonical affine/Gamma operands")
    need(before(f[NS+"W0PaidBank"],"def quadraticW0PaidRemainders : Fin 6→QuadraticTimeTapes :=",
                "noncomputable def quadraticW0PaidPowerBank")==
         "![quadraticW0Tape,quadraticW0SquareRemainder,quadraticW0CubeRemainder,"
         "quadraticW0Power4Remainder,quadraticW0Power5Remainder,quadraticW0Power6Remainder]",
         "wrong actual paid power order")
    h = re.sub(r"\s+","",f[NS+"SharedExteriorPowers"])
    need("![d^6,d^5*p0,d^4*p1,d^3*p2,d^2*p3,d*p4,p5]" in h and
         "letT:=quadraticHomogeneousPowerTermsdpT6-4*T5+5*T4-2*T3" in h,
         "wrong stock guard scaling")
    need(before(f[NS+"W0TapeInput"],"def quadraticW0CentreTape : Fin 4→ℤ :=",
                "def quadraticW0JetNumerator")=="lets:ℤ:=13^18![6*s,11*s,0,-s]",
         "wrong stock P1 centre basis")


def load(repo):
    helpers = {HELPER:HELPER_SHA,HELPER_RECEIPT:HELPER_RECEIPT_SHA}
    tools = {k:pin(repo/k,h) for k,h in helpers.items()}
    prior = json.loads(tools[HELPER_RECEIPT])
    need(prior["generator_sha256"]==HELPER_SHA and prior["selector"]=="W0 doubled signed c2.b only",
         "unexpected immutable integer methods ancestry")
    B = {"__name__":"_rk_w0_r2_linear_methods_only","__file__":str(repo/HELPER)}
    exec(compile(tools[HELPER],str(repo/HELPER),"exec"),B)
    need(B["NS"]==NS and B["PREFIX"]==PREFIX and B["DEN"]==D_EXPECTED and
         not any(B["observed"].values()),"integer method schema or counters")
    B["CAPS"] = dict(CAPS)
    raw = {k:pin(repo/(PREFIX+k+".lean"),h) for k,h in PINS.items()}
    count = sum(map(len,raw.values()))+sum(map(len,tools.values()))
    need(len(raw)==9 and len(helpers)==2 and count<=CAPS["input_total_bytes"],"aggregate input cap")
    f = {k:v.decode("utf-8") for k,v in raw.items()}
    links(B,f)
    return B,f,count,{**{PREFIX+k+".lean":v for k,v in PINS.items()},**helpers}


def power(B,f,tag,digits):
    z = "quadraticW0"+tag
    txt = B["before"](f[NS+"W0"+tag],f"def {z}Remainder : QuadraticTimeTapes :=",
                      f"def {z}Carry : QuadraticTimeTapes :=")
    rows = B["rows_of"](txt,"",4)
    token = re.compile(rf"-?0x[0-9a-f]{{1,{digits}}}")
    bank = []
    for row in rows:
        parts = row.split(",")
        need(len(parts)==33 and all(token.fullmatch(x) for x in parts),"paid power width/token cap")
        bank.append([int(x,16) for x in parts[:N]])
    return bank


def primary(B,f):
    g,m = B["guard"],B["mul"]
    D = B["DEN"]
    p1 = B["original_tape"](f[NS+"JetLiteral"],f[NS+"W0TapeInput"])
    need(len(p1)==4 and all(len(row)==19 for row in p1),"paid P1 shape")
    a = [[g(-v) for v in row] for row in p1]
    a[0][0] = g(m(3,D)+a[0][0])
    p = {j:power(B,f,label,digits) for j,label,digits in POWER}
    d2 = m(D,D)
    d3 = m(d2,D)
    w5,w4,w3 = m(4,D),m(5,d2),m(2,d3)
    gamma = []
    for k in range(4):
        row = []
        for i in range(N):
            left = g(p[6][k][i]-m(w5,p[5][k][i]))
            right = g(m(w4,p[4][k][i])-m(w3,p[3][k][i]))
            row.append(g(left+right))
        gamma.append(row)
    return a,gamma,p


def independent(B,f,a,gamma,p):
    g,m = B["guard"],B["mul"]
    D = B["DEN"]
    # A: cross-multiply original signed rational limbs, including
    # the affine constant separately. No exact division is reused.
    for k,(n,h) in enumerate(((3,2),(-11,4),(0,1),(1,4))):
        need(m(h,a[k][0])==m(n,D),"affine centre independent check failed")
    raw = B["before"](f[NS+"JetLiteral"],"def quadraticJetLimbData : Fin 18 → Fin 4 → ℤ × ℕ :=",
                      "\nvariable {R :")
    rows = B["rows_of"](raw,"!",18)
    pair = r"\((-?0x[0-9a-f]{1,55}),(0x[0-9a-f]{1,17})\)"
    for i,row in enumerate(rows,1):
        pairs = re.findall(pair,row)
        need(len(pairs)==4 and row==",".join(f"({n},{h})" for n,h in pairs),"original signed affine pairs")
        for k,(n,h) in enumerate(pairs):
            need(m(a[k][i],int(h,16))==m(-D,int(n,16)),"affine coefficient independent check failed")
    # Gamma: nested Horner in D on each exact slot, not the
    # primary pre-scaled lanes. No expansion of a power of V.
    for k in range(4):
        for i in range(N):
            v = m(-2,p[3][k][i])
            v = g(m(D,v)+m(5,p[4][k][i]))
            v = g(m(D,v)+m(-4,p[5][k][i]))
            v = g(m(D,v)+p[6][k][i])
            need(v==gamma[k][i],"Gamma Horner independent check failed")


def emit(B,a,gamma):
    def vec(p):
        return "!["+",\n    ".join(B["fmt_list"](row) for row in p)+"]"
    return f"""module

public import RKCert.ReviewedNative.{NS}W0R2FactorTapes

@[expose] public section

/-! Data only: the affine and 29-slot Gamma factors for W=0 r2.
No convolution, target, or Lean equality is asserted here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0R2AffineLiteral : QuadraticTimeTapes :=
  {vec(a)}

def quadraticW0R2Guard29Literal : QuadraticTimeTapes :=
  {vec(gamma)}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    ap = argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument("--selector",required=True,action="append",choices=(SEL,))
    ap.add_argument("--repo",required=True,type=Path)
    ap.add_argument("--out",required=True,type=Path)
    args = ap.parse_args()
    need(args.selector==[SEL],"exactly one affine/Gamma selector")
    repo,out = args.repo,args.out
    need(repo.is_absolute() and repo.is_dir() and not repo.is_symlink(),"absolute canonical repo")
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink() and not os.path.lexists(out),
         "isolated absent output required")
    B,f,count,pins = load(repo)
    a,gamma,paid = primary(B,f)
    independent(B,f,a,gamma,paid)
    need(all(len(r)==19 and all(abs(x).bit_length()<=290 for x in r) for r in a) and
         all(len(r)==29 and all(abs(x).bit_length()<=698 for x in r) for r in gamma),"literal output bounds")
    need(tuple(B["observed"][k] for k in ("scalar_products","packed_products","exact_divisions"))==
         (1295,0,72),"fixed linear bank counts")
    data = emit(B,a,gamma)
    order = f"{sha(data)}  {PREFIX}{LEAF}\n".encode("ascii")
    rec = {"schema":"sdirk8-w0-r2-factor-bank-v1","selector":SEL,
           "scope":"linear A and Gamma only; no time convolution, H dot Q or target",
           "generator_sha256":sha(Path(__file__).read_bytes()),"input_pins":pins,"input_total_bytes":count,
           "affine":"3D-P1","guard":"P6-4D*P5+5D^2*P4-2D^3*P3","D":D_EXPECTED,
           "literal_dimensions":{"affine":[4,19],"Gamma":[4,29]},
           "power_input_slots":[33,33,33,33],"power_retained_slots":29,
           "power_input_hex_digits":[121,138,156,174],"output_coefficient_bits":[290,698],
           "independent_slot_checks":{"affine":76,"Gamma":116},
           "caps":CAPS,"observed":B["observed"],"lean_sha256":sha(data),"order_sha256":sha(order)}
    receipt = (json.dumps(rec,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)+len(order)+len(receipt)<=CAPS["output_total_bytes"],"linear output byte cap")
    out.mkdir(exist_ok=False)
    for name,raw in ((LEAF,data),("ORDER.sha256",order),("receipt.json",receipt)):
        with (out/name).open("xb") as stream:
            stream.write(raw)
    print(json.dumps({"selector":SEL,"observed":B["observed"],"lean_sha256":sha(data),
                      "order_sha256":sha(order),"receipt_sha256":sha(receipt)},sort_keys=True))


if __name__=="__main__":
    main()
