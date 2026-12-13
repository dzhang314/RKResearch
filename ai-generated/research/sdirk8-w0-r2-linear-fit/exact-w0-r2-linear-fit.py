#!/usr/bin/env python3
"""One four-row exact outside-scale r2 audit. 116 small target slots.

Read only the paid bare time remainders and original q2 fractions; no
convolution, determinant, packing, other residual, or Lean invocation.
"""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
SEL = "w0-r2-linear-fit"
OLD = "ai-generated/research/sdirk8-w0-r0-linear-fit/"
METHOD = OLD+"exact-w0-r0-linear-fit.py"
METHOD_RC = OLD+"receipt.json"
FIRST = "ai-generated/research/sdirk8-w0-r2-bare-one/"
TAIL = "ai-generated/research/sdirk8-w0-r2-bare-tail/"
FILES = {
    NS+"W0R2BareZeroData": "13fcd23d34b6f83c51691215b793e0f01fc4a32cc806c3eb4b2cb2b59d71dcc8",
    NS+"W0R2BareZeroChecked": "0962541d4d56f6496350ab0afa974bcc1e55d2e5ef25f0c0d689038b1522cd63",
    NS+"W0R2BareOneData": "11b97074893a930629194be0501a195438356c187694e96786af1bc10c7a9f1f",
    NS+"W0R2BareOneChecked": "3db2c035c1df140496309509aeb7a4082af67fd8d80ae89bae5c9987abea2fde",
    NS+"W0R2BareTwoData": "18e5890c6e3ec7e90da4b01d639a6e35d33f4337649ba9581d423afba06b2c9e",
    NS+"W0R2BareTwoChecked": "a70f692cd7a00b68cc9082ac8eecc185ead68cff50e1aca451474ef7392dd540",
    NS+"W0R2BareThreeData": "6d8c54239adfbccf9572e40e5e49439d7189bf7faca75cb5574367d03f89265a",
    NS+"W0R2BareThreeChecked": "cc24e52bda0f6563942bba3cc5ff4ac7225a02cd99608cb5c009ccf4f0a1c4f7",
    NS+"W0R2BareChecked": "5b36ddc7c1f1645a86c0e16199742aaf3924d2b5e50b8b4ab154d4af132945db",
    NS+"W0R2BareActualRestore": "f6009ec5af5f72b486227f8056ee74afee1c532714ff560ea6b218e9c46847b2",
    NS+"W0R2TargetPalette": "1a913d8358093718a44ded270fe4529e5d7b7619abf09c389b13e689a8895b97",
    NS+"W0R2TargetRead": "0723bad73b8f195980fc6cdb0a3d75c7822f8a7111c4f62bebf34db214c06312",
    NS+"W0R0DenominatorPalette": "0774dc0de1ae5e2ba33636d6b2437fc255c51ef51d605e0d0693c9902cb9e8ac",
    NS+"W0TapeInput": "94477cb7401250b8d25dc579d853f9bf102ab4ea5baa06c159a89c50c8ecc690",
    NS+"StrippedCentreData": "f592b96f574b2e158a346fdb78a76d256e2d8fd2e3db453761d3d901533c19c2",
}
AUX = {
    "ai-generated/research/sdirk8-w0-r0-linear-fit/exact-w0-r0-linear-fit.py": "d63a7946f26afb4c76504557e61805332b6f526cd5a193a4d9d73c5dae9ca40d",
    "ai-generated/research/sdirk8-w0-r0-linear-fit/receipt.json": "a6a075eeb4477e30c50607cd30d8acc3cb4e6ffdc6599c29fed2f3523114349c",
    "ai-generated/research/sdirk8-w0-r2-bare-tail/SHA256SUMS": "9e395942f6b826d7eaac4181b66ce95d60417ff96c3e1c76776a078cce658cc8",
    "ai-generated/research/sdirk8-w0-r2-bare-one/ORDER.sha256": "bafb5ee6356f1b321add4a2343575a511ac335534dac933e25e0494d44790768",
    "ai-generated/research/sdirk8-w0-r2-bare-one/receipt.json": "900e18807c44921ebc08734fe4461d8567c7f28f44925ef3a12ce767bdb63df9",
    "ai-generated/research/sdirk8-w0-r2-bare-tail/zero/ORDER.sha256": "a98696b0ae27061c5add665eab8b860a69a235106a77a8074736bdc7c2f27542",
    "ai-generated/research/sdirk8-w0-r2-bare-tail/zero/receipt.json": "b3f7801c01eaa23ca447bd863a1ca692645be3e2789837f6e79f61d19d07475b",
    "ai-generated/research/sdirk8-w0-r2-bare-tail/two/ORDER.sha256": "d0327b75fa7e35a84f199d34ac4ff7f31fa66808579b89c71d3a3d16a627d1a6",
    "ai-generated/research/sdirk8-w0-r2-bare-tail/two/receipt.json": "cdc00e11a5d52577e3efd623a02856c21a815d15289747a22a90342e081d08bf",
    "ai-generated/research/sdirk8-w0-r2-bare-tail/three/ORDER.sha256": "d80b3b3b37b23a808b86892b712c81853f0306389c48a85bb14b963cb676e8c4",
    "ai-generated/research/sdirk8-w0-r2-bare-tail/three/receipt.json": "ce5dcc9ba5167b8fb5de8dd82e7da09c1f6daef021ad1ebca6825a589d69cf63",
}
LABELS = ("Zero","One","Two","Three")
BITS = (1528,1526,1531,1529)
CAPS = {"input_file_bytes":65536,"input_total_bytes":229376,"output_total_bytes":16384,
        "scalar_products":534,"scalar_bits":1664,"packed_products":0,"exact_divisions":0}


def need(ok,why):
    if not ok:
        raise SystemExit(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def pin(path,h):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size<=CAPS["input_file_bytes"],
         f"bad pinned input {path}")
    raw = path.read_bytes()
    need(len(raw)<=CAPS["input_file_bytes"] and sha(raw)==h,f"input pin mismatch {path}")
    return raw


def load(repo):
    files = {k:pin(repo/(PREFIX+k+".lean"),h) for k,h in FILES.items()}
    aux = {k:pin(repo/k,h) for k,h in AUX.items()}
    count = sum(map(len,files.values()))+sum(map(len,aux.values()))
    need(len(files)==15 and len(aux)==11 and count<=CAPS["input_total_bytes"],"fixed input count or bytes")
    rec = json.loads(aux[METHOD_RC])
    need(rec["selector"]=="w0-r0-linear-fit" and rec["generator_sha256"]==AUX[METHOD],
         "old pure methods ancestry")
    H = {"__name__":"_rk_w0_r2_linear_fit_helpers_only","__file__":str(repo/METHOD)}
    exec(compile(aux[METHOD],str(repo/METHOD),"exec"),H)
    need(H["NS"]==NS and H["PREFIX"]==PREFIX and not any(H["obs"].values()),
         "old pure methods schema or nonzero counters")
    H["CAPS"] = dict(CAPS)
    for j,label in enumerate(LABELS):
        archive = FIRST if j==1 else TAIL+label.lower()+"/"
        r = json.loads(aux[archive+"receipt.json"])
        f = NS+"W0R2Bare"+label+"Data"
        order = f"{FILES[f]}  {PREFIX}{f}.lean\n".encode("ascii")
        need(aux[archive+"ORDER.sha256"]==order and r["order_sha256"]==sha(order)
             and r["lean_sha256"]==FILES[f] and r["radical_limb"]==j and r["split"]==[29,28]
             and r["selector"]=="w0-r2-bare-"+label.lower()
             and r["output_coefficient_bit_cap"]==BITS[j] and r["external_scale_multiplies"]==0,
             "wrong paid bare leaf provenance")
    return H,{k:v.decode("utf-8") for k,v in files.items()},count


def links(H,files):
    between = H["between"]
    read = files[NS+"W0R2TargetRead"]
    palette = files[NS+"W0R2TargetPalette"]
    need(between(files[NS+"W0R2BareChecked"],
                 "def quadraticW0R2BareCheckedTape : QuadraticTimeTapes :=",
                 "theorem quadratic_w0_r2_bare_checked_length")==
         "![quadraticW0R2BareZeroRemainder,quadraticW0R2BareOneRemainder,"
         "quadraticW0R2BareTwoRemainder,quadraticW0R2BareThreeRemainder]",
         "wrong paid bare tape radical order")
    need(between(read,"def quadraticW0R2SmallNumerator (i : Fin 29) (k : Fin 4) : ℤ :=",
                 "def quadraticW0R2SmallTape")==
         "(quadraticStrippedCentreQ2i.succk).1*(13:ℤ)^(29-quadraticW0R2DenExponentik)" and
         between(read,"def quadraticW0R2SmallTape : QuadraticTimeTapes :=",
                 "theorem quadratic_w0_r2_small_tape_length")==
         "funk=>List.ofFn(funi=>quadraticW0R2SmallNumeratorik)",
         "wrong exact q2 target numerator or position")
    need(between(palette,"def quadraticW0R2DenExponent (i : Fin 29) (k : Fin 4) : ℕ :=",
                 "theorem quadratic_w0_r2_original_zero")==
         "(quadraticW0R2DenIndexik).val+1","wrong q2 denominator exponent")
    for key,value in (("SmallDen","13^29"),("OuterScale","8*4^14*13^223")):
        need(re.findall(rf"^def quadraticW0R2{key} : ℕ := (.+)$",palette,re.M)==[value],
             "wrong outside scale or common denominator")
    need(re.findall(r"^def quadraticW0Den : ℕ := (.+)$",files[NS+"W0TapeInput"],re.M)==["4*13^18"],
         "wrong live D")


def branch_two(H,text):
    marker = "def quadraticStrippedCentreQ : Fin 3 → Fin 30 → Fin 4 → ℤ × ℕ :="
    need(text.count(marker)==1,"wrong original fraction ingress")
    rhs = text.split(marker,1)[1].lstrip()
    need(rhs.startswith("!["),"wrong original table")
    pos = 2
    for branch in range(3):
        while rhs[pos].isspace():
            pos += 1
        need(rhs[pos:pos+2]=="![","bad original branch opener")
        depth = 0
        for end in range(pos+1,len(rhs)):
            c = rhs[end]
            if c=="[":
                depth += 1
            elif c=="]":
                depth -= 1
                if depth==0:
                    break
        need(depth==0 and rhs[end]=="]","unclosed original branch")
        after = end+1
        while rhs[after].isspace():
            after += 1
        if branch<2:
            # Skip the other branch texts structurally; never decode their coefficients.
            need(rhs[after]==",","bad original branch delimiter")
            pos = after+1
        else:
            need(rhs[after]=="]","bad original outer table delimiter")
            return H["compact"](rhs[pos:end+1])
    raise SystemExit("missing original q2")


def original_target(H,files):
    q = branch_two(H,files[NS+"StrippedCentreData"])
    r = H["vect_rows"](q,30)
    need(r[0]=="(0x0,0x1),(0x0,0x1),(0x0,0x1),(0x0,0x1)","wrong unused q2 order-zero slot")
    pairs = []
    for row in r[1:]:
        m = re.findall(r"\((-?0x[0-9a-f]{1,95}),(0x[0-9a-f]{1,29})\)",row)
        need(len(m)==4 and row==",".join(f"({n},{d})" for n,d in m),"wrong selected q2 pair syntax")
        row = [(H["guard"](int(n,16)),H["guard"](int(d,16))) for n,d in m]
        need(all(n!=0 and 0<d and d.bit_length()<=116 for n,d in row),"q2 rational coefficient cap")
        pairs.append(row)
    return pairs,sha(q.encode("ascii"))


def denominators(H,files):
    between = H["between"]
    lit = between(files[NS+"W0R0DenominatorPalette"],"def quadraticW0R0DenPalette : Fin 30→ℕ :=",
                  "def quadraticW0R0DenIndex")
    need(lit.startswith("![") and lit.endswith("]"),"wrong literal denominator list")
    toks = lit[2:-1].split(",")
    need(len(toks)==30 and all(re.fullmatch(r"0x[0-9a-f]{1,29}",s) for s in toks),"wrong denominator word")
    grid = between(files[NS+"W0R2TargetPalette"],"def quadraticW0R2DenIndex : Fin 29→Fin 4→Fin 29 :=",
                   "def quadraticW0R2DenExponent")
    ix = []
    for row in H["vect_rows"](grid,29):
        t = row.split(",")
        need(len(t)==4 and all(re.fullmatch(r"[0-9]{1,2}",s) for s in t),"wrong target indices")
        r = [int(s,10) for s in t]
        need(all(0<=j<29 for j in r),"target exponent exceeds 29")
        ix.append(r)
    return [H["guard"](int(s,16)) for s in toks[:29]],ix


def bare(H,files):
    out = []
    for label,bits in zip(LABELS,BITS):
        s = "quadraticW0R2Bare"+label
        body = H["between"](files[NS+"W0R2Bare"+label+"Data"],
                             f"def {s}Remainder : ZP :=",f"def {s}Carry : ZP :=")
        need(body.startswith("[") and body.endswith("]"),"wrong bare time list delimiters")
        vals = body[1:-1].split(",")
        token = re.compile(rf"-?0x[0-9a-f]{{1,{(bits+3)//4}}}")
        need(len(vals)==29 and all(token.fullmatch(t) for t in vals),"wrong bare width or token")
        row = [H["guard"](int(t,16)) for t in vals]
        need(all(abs(t).bit_length()<=bits for t in row),"wrong bare coefficient cap")
        out.append(row)
    return out


def check(H,target,table,ix,left):
    m,g,rep = (H[k] for k in ("mul","guard","repeat"))
    p = [1]
    for _ in range(29):
        p.append(m(p[-1],13))
    need(table==p[1:],"paid denominator ladder mismatch")
    S = g(m(rep(p[29],7),p[20])<<31)
    need(S>0 and S.bit_length()<=923,"outer scale cap")
    # Independently build the raw 8D^14, not from S or L.
    D = g(rep(13,18)<<2)
    need(D==449821627807829572516,"live integer D mismatch")
    raw = g(rep(D,14)<<3)
    need(m(S,p[29])==raw,"wrong common denominator / outside scale split")
    den_checks,linear,cross = 0,0,0
    for i,row in enumerate(target):
        for k,(n,d) in enumerate(row):
            j = ix[i][k]  # e=j+1, so 29-e=28-j.
            need(d==table[j],f"q2 denominator differs at radical {k}, original index {i+1}")
            den_checks += 1
            num = m(n,p[28-j])
            need(abs(num).bit_length()<=496,"small q2 target numerator cap")
            z = left[k][i]
            need(z==m(S,num),f"linear comparison differs at radical {k}, original index {i+1}")
            linear += 1
            need(m(d,z)==m(raw,n),f"raw independent cross product differs at radical {k}, original index {i+1}")
            cross += 1
    need((den_checks,linear,cross)==(116,116,116),"incomplete comparison coverage")
    return S,raw


def main():
    ap = argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument("--selector",required=True,action="append",choices=(SEL,))
    ap.add_argument("--repo",required=True,type=Path)
    ap.add_argument("--out",required=True,type=Path)
    args = ap.parse_args()
    need(args.selector==[SEL],"one fixed r2 outside-scale exact audit")
    repo,out = args.repo,args.out
    need(repo.is_absolute() and repo.is_dir() and not repo.is_symlink(),"absolute canonical repo")
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink() and
         not os.path.lexists(out) and repo not in out.parents,"isolated absent output required")
    H,f,count = load(repo)
    links(H,f)
    target,qhash = original_target(H,f)
    table,ix = denominators(H,f)
    left = bare(H,f)
    S,raw = check(H,target,table,ix,left)
    need(tuple(H["obs"][k] for k in ("scalar_products","packed_products","exact_divisions"))==
         (534,0,0),"fixed singleton operation counts")
    rec = {"selector":SEL,"scope":"r2 exact outside-scale scalar comparison only",
           "generator_sha256":sha(Path(__file__).read_bytes()),"input_total_bytes":count,
           "input_pins":{PREFIX+k+".lean":v for k,v in FILES.items()},"archive_pins":AUX,
           "original_q2_branch_sha256":qhash,"time_lengths":[29]*4,
           "original_target_orders":[1,29],"original_q2_constant_zero_pairs":4,
           "denominator_checks":116,"linear_checks":116,"independent_cross_checks":116,
           "formula":"B[k][i]=S2*n[i+1,k]*13^(29-e[i+1,k]); h[i+1,k]*B[k][i]=(8D^14)*n[i+1,k]",
           "S2_hex":hex(S),"raw_scale_hex":hex(raw),"caps":CAPS,"observed":H["obs"]}
    data = (json.dumps(rec,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(data)<=CAPS["output_total_bytes"],"receipt byte cap")
    out.mkdir(exist_ok=False)
    with (out/"receipt.json").open("xb") as stream:
        stream.write(data)
    print(json.dumps({"selector":SEL,"linear":116,"independent":116,"observed":H["obs"],
                      "receipt_sha256":sha(data)},sort_keys=True))


if __name__=="__main__":
    main()
