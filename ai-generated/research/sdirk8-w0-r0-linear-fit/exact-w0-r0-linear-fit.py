#!/usr/bin/env python3
"""One exact outside-scale comparison of W0 residual r0 only.

Read the already checked determinant and original row-zero fraction
literal. Compare the small common-denominator route and a separately
built raw cross-multiplication route. No packing, no determinant
arithmetic, no residual 1/2, no incidence, and no Lean invocation.
"""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path

NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
PINS = {
    NS+"W0R0DotZeroData": "26a002b9ad62920a613f5dff7611e94eb454f5d9aa4e434b22c5f1ee8b801a9a",
    NS+"W0R0DotOneData": "3ff2a7d1b477ff9b0d54091d9bea7e87b95ef91b662cbadcea4feafd6047a32e",
    NS+"W0R0DotTwoData": "e12b0e19e94ca0a8b9b1f49b71993ee18a174aff9b6ae35a19ec02274cbd4978",
    NS+"W0R0DotThreeData": "a39f99c0f3858c8537fb5e14e443855bbf62c3ee4f5b2482510ec11a30913eb7",
    NS+"W0R0DotChecked": "cafdbdc82ef9d6d1243c8b051f59e150338b6ff47120f2567bb571078c6d4f33",
    NS+"W0R0DotTailAssembly": "3a10a6d4010ec5ee44e21aa72c353df076c5a324b7603be53c5c69efc0428198",
    NS+"StrippedCentreData": "f592b96f574b2e158a346fdb78a76d256e2d8fd2e3db453761d3d901533c19c2",
    NS+"W0R0DenominatorPalette": "0774dc0de1ae5e2ba33636d6b2437fc255c51ef51d605e0d0693c9902cb9e8ac",
    NS+"W0R0CommonTargetRead": "74e4d3b5f78a2947f76d6a78d1cbb4a4b1a80ad5beab955c0205514270c74143",
    NS+"W0R0OutsideScale": "cf917b6fb5e769d09af7c8dee7d757b945564fac30991f39f83be42dc6ab379d",
    NS+"W0TapeInput": "94477cb7401250b8d25dc579d853f9bf102ab4ea5baa06c159a89c50c8ecc690",
    "IntegerPolyRootReplay": "d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
}
LABELS = ("Zero","One","Two","Three")
DOT_BITS = (1173,1171,1176,1174)
CAPS = {"input_file_bytes":65536,"input_total_bytes":262144,"output_total_bytes":16384,
        "scalar_products":600,"scalar_bits":1300,"packed_products":0,"exact_divisions":0}
obs = {"scalar_products":0,"scalar_bits":0,"packed_products":0,"exact_divisions":0}


def need(ok, msg):
    if not ok:
        raise SystemExit(msg)


def sha(s):
    return hashlib.sha256(s).hexdigest()


def pin(path,h):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size <= CAPS["input_file_bytes"],
         f"bad immutable input {path}")
    raw = path.read_bytes()
    need(len(raw) <= CAPS["input_file_bytes"] and sha(raw)==h,f"immutable SHA mismatch {path}")
    return raw


def guard(n):
    nb = abs(n).bit_length()
    need(nb<=CAPS["scalar_bits"],"scalar register cap")
    obs["scalar_bits"] = max(obs["scalar_bits"],nb)
    return n


def mul(a,b):
    obs["scalar_products"] += 1
    need(obs["scalar_products"] <= CAPS["scalar_products"],"scalar product cap")
    return guard(a*b)


def repeat(a,n):
    v = 1
    for _ in range(n):
        v = mul(v,a)
    return v


def compact(s):
    return "".join(s.split())


def between(text,first,last):
    need(text.count(first)==text.count(last)==1,f"bad definition anchor {first}")
    i,j = text.index(first)+len(first),text.index(last)
    need(i<j,f"reversed definition anchor {first}")
    return compact(text[i:j])


def definitions(files):
    dot = between(files[NS+"W0R0DotChecked"],"def quadraticW0R0DotCheckedTape : QuadraticTimeTapes :=",
                  "theorem quadratic_w0_r0_dot_det_read ")
    need(dot=="quadraticW0R0DotTapequadraticW0R0DotZeroRemainderquadraticW0R0DotTwoRemainder"
              "quadraticW0R0DotThreeRemainder","wrong paid dot remainder order")
    tail = between(files[NS+"W0R0DotTailAssembly"],"def quadraticW0R0DotTape (r0 r2 r3 : ZP) : QuadraticTimeTapes :=",
                   "theorem quadratic_w0_r0_dot_det_read_of_rest ")
    need(tail=="![r0,quadraticW0R0DotOneRemainder,r2,r3]","wrong paid dot tuple order")
    target = files[NS+"W0R0CommonTargetRead"]
    read = between(target,"def quadraticW0R0SmallNumerator (i : Fin 30) (k : Fin 4) : ℤ :=",
                   "def quadraticW0R0SmallTape")
    need(read=="(quadraticStrippedCentreQ0ik).1*(13:ℤ)^(30-quadraticW0R0DenExponentik)",
         "original target numerator formula changed")
    need(between(target,"def quadraticW0R0SmallTape : QuadraticTimeTapes :=",
                 "def quadraticW0R0ShiftedSmallTape") ==
         "funk=>List.ofFn(funi=>quadraticW0R0SmallNumeratorik)","wrong tail coordinate order")
    need(between(target,"def quadraticW0R0ShiftedSmallTape : QuadraticTimeTapes :=",
                 "theorem quadratic_w0_r0_small_tape_length") ==
         "funk=>shift(quadraticW0R0SmallTapek)3","wrong three structural zeros")
    dsrc = files[NS+"W0TapeInput"]
    need(re.findall(r"^def quadraticW0Den : ℕ := (.+)$",dsrc,re.M)==["4*13^18"],
         "wrong literal live D")
    psrc = files[NS+"W0R0DenominatorPalette"]
    for key,val in (("SmallDen","13^30"),("OuterScale","8*4^13*13^204")):
        need(re.findall(rf"^def quadraticW0R0{key} : ℕ := (.+)$",psrc,re.M)==[val],
             f"wrong scale definition {key}")
    need(between(psrc,"def quadraticW0R0DenExponent (j : Fin 30) (k : Fin 4) : ℕ :=",
                 "theorem quadratic_w0_r0_den_palette_read") ==
         "(quadraticW0R0DenIndexjk).val+1","denominator exponent ordering changed")
    fit = between(files[NS+"W0R0OutsideScale"],"def QuadraticW0R0LinearFit (p : QuadraticTimeTapes) : Prop :=",
                  "section\nvariable {R")
    need(fit=="∀k:Fin4,pk=IntegerPolyRootReplay.scale(quadraticW0R0OuterScale:ℤ)(quadraticW0R0ShiftedSmallTapek)",
         "stock outside-scale fit differs")
    scale = between(files["IntegerPolyRootReplay"],"def scale (r : Int) (p : ZP) : ZP :=","def sub ")
    need(scale=="p.map(func=>r*c)","stock scalar map differs")


def vect_rows(t,n):
    need(t.startswith("![") and t.endswith("]"),"bad vector delimiters")
    inner = t[2:-1]
    rows = re.findall(r"!\[([^\[\]]*)\]",inner)
    need(len(rows)==n and inner==",".join("!["+s+"]" for s in rows),"bad source row delimiters/length")
    return rows


def row_zero(text):
    marker = "def quadraticStrippedCentreQ : Fin 3 → Fin 30 → Fin 4 → ℤ × ℕ :="
    need(text.count(marker)==1,"wrong original fraction ingress")
    tail = text.split(marker,1)[1].lstrip()
    need(tail.startswith("![!["),"wrong first residual branch")
    depth = 0
    # Start at the first branch's opening bracket; do not scan its siblings.
    for j in range(3,len(tail)):
        c = tail[j]
        if c=="[":
            depth += 1
        if c=="]":
            depth -= 1
            if depth==0:
                need(tail[j+1:].lstrip().startswith(","),"original row-zero delimiter")
                return compact(tail[2:j+1])
    raise SystemExit("unterminated original row zero")


def fractions(text):
    first = row_zero(text)
    out = []
    for row in vect_rows(first,30):
        ts = re.findall(r"\((-?0x[0-9a-f]{1,98}),(0x[0-9a-f]{1,28})\)",row)
        need(len(ts)==4 and row==",".join(f"({a},{b})" for a,b in ts),"malformed row-zero exact pair")
        vals = [(guard(int(n,16)),guard(int(d,16))) for n,d in ts]
        need(all(abs(n).bit_length()<=392 and 0<d and d.bit_length()<=112 for n,d in vals),
             "original numerator/denominator cap")
        out.append(vals)
    return out,sha(first.encode("ascii"))


def denominator_palette(text):
    palette = between(text,"def quadraticW0R0DenPalette : Fin 30→ℕ :=","def quadraticW0R0DenIndex")
    need(palette.startswith("![") and palette.endswith("]"),"bad literal palette")
    toks = palette[2:-1].split(",")
    need(len(toks)==30 and all(re.fullmatch(r"0x[0-9a-f]{1,28}",x) for x in toks),"bad literal palette width")
    values = [guard(int(x,16)) for x in toks]
    ix = between(text,"def quadraticW0R0DenIndex : Fin 30→Fin 4→Fin 30 :=","def quadraticW0R0DenExponent")
    indices = []
    for row in vect_rows(ix,30):
        s = row.split(",")
        need(len(s)==4 and all(re.fullmatch(r"[0-9]{1,2}",x) for x in s),"bad palette index tuple")
        tup = [int(x,10) for x in s]
        need(all(0<=x<30 for x in tup),"palette index out of range")
        indices.append(tup)
    return values,indices


def determinant(files):
    out = []
    for label,bits in zip(LABELS,DOT_BITS):
        root = f"quadraticW0R0Dot{label}"
        text = files[NS+"W0R0Dot"+label+"Data"]
        body = between(text,f"def {root}Remainder : ZP :=",f"def {root}Carry : ZP :=")
        need(body.startswith("[") and body.endswith("]"),"bad paid dot remainder delimiters")
        s = body[1:-1].split(",")
        need(len(s)==33 and all(re.fullmatch(r"-?0x[0-9a-f]{1,294}",x) for x in s),"bad paid 33-slot dot list")
        row = [guard(int(x,16)) for x in s]
        need(all(abs(x).bit_length()<=bits for x in row),"paid dot coefficient cap")
        out.append(row)
    return out


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--selector",required=True,action="append",choices=("w0-r0-linear-fit",))
    parser.add_argument("--repo",required=True,type=Path)
    parser.add_argument("--out",required=True,type=Path)
    args = parser.parse_args()
    need(args.selector==["w0-r0-linear-fit"],"only one fixed W0 r0 linear-fit invocation")
    out = args.out
    need(args.repo.is_absolute() and args.repo.is_dir(),"absolute canonical repo required")
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink()
         and not os.path.lexists(out),"absolute isolated absent output required")
    need(len(PINS)==12,"wrong fixed pin count")
    files,count = {},0
    for k,h in PINS.items():
        raw = pin(args.repo/(PREFIX+k+".lean"),h)
        count += len(raw)
        need(count <= CAPS["input_total_bytes"],"aggregate input byte cap")
        files[k] = raw.decode("utf-8")
    definitions(files)
    signed,first_sha = fractions(files[NS+"StrippedCentreData"])
    palette,ix = denominator_palette(files[NS+"W0R0DenominatorPalette"])
    dot = determinant(files)
    prefix_checked = 0
    for k in range(4):
        for j in range(3):
            need(dot[k][j]==0,f"nonzero checked prefix k={k} j={j}")
            prefix_checked += 1

    # Primary scale and denominator route, independent of D construction.
    p = [1]
    for _ in range(30):
        p.append(mul(p[-1],13))
    need(p[17].bit_length()<=63 and p[29].bit_length()<=108 and p[30].bit_length()<=112,
         "small power bounds")
    need(palette==p[1:],"literal denominator palette did not match 13^e")
    L = p[30]
    S = guard(repeat(p[17],12)<<29)
    need(S > 0 and S.bit_length()<=785,"outer scale bound")

    # Independent raw-characteristic-zero scaling: D = 4 * 13^18.
    D = guard(repeat(13,18)<<2)
    need(D==449821627807829572516 and D.bit_length()<=69,"live D constant differs")
    rawscale = guard(repeat(D,13)<<3)
    need(rawscale.bit_length()<=900 and mul(S,L)==rawscale,"scale split identity differs")
    palette_checks,primary_checks,cross_checks = 0,0,0
    for i,row in enumerate(signed):
        for k,(n,h) in enumerate(row):
            j = ix[i][k]
            need(h==palette[j],f"original denominator differs k={k} i={i}")
            palette_checks += 1
            small = mul(n,p[29-j])
            need(abs(small).bit_length()<=500,"small target coefficient cap")
            t = dot[k][i+3]
            need(t==mul(S,small),f"exact linear fit differs k={k} i={i}")
            primary_checks += 1
            need(mul(h,t)==mul(rawscale,n),f"independent raw cross equality differs k={k} i={i}")
            cross_checks += 1
    need((prefix_checked,palette_checks,primary_checks,cross_checks)==(12,120,120,120),
         "wrong coverage of exact 132-slot comparison")
    need((obs["scalar_products"],obs["packed_products"],obs["exact_divisions"])==(554,0,0),
         "fixed r0 linear operation count differs")
    rec = {"selector":"w0-r0-linear-fit","scope":"existing W0 r0 bare determinant vs exact outside-scale target only",
           "generator_sha256":sha(Path(__file__).read_bytes()),"input_pins":{PREFIX+k+".lean":h for k,h in PINS.items()},
           "input_total_bytes":count,"original_row0_source_sha256":first_sha,
           "time_lengths":[33]*4,"prefix_zeros":prefix_checked,"denominator_checks":palette_checks,
           "primary_exact_linear_checks":primary_checks,"independent_raw_cross_checks":cross_checks,
           "formula":"T[k][i+3] = S*N[i,k]*13^(30-e[i,k]); independent h[i,k]*T[k][i+3] = (8*D^13)*N[i,k]",
           "outer_scale_hex":hex(S),"pow13_17_hex":hex(p[17]),"caps":CAPS,"observed":obs}
    receipt = (json.dumps(rec,indent=2,sort_keys=True)+"\n").encode("utf-8")
    need(len(receipt)<=CAPS["output_total_bytes"],"receipt byte cap")
    out.mkdir(exist_ok=False)
    with (out/"receipt.json").open("xb") as f:
        f.write(receipt)
    print(json.dumps({"selector":"w0-r0-linear-fit","prefix_zeros":12,"primary":120,"independent":120,
                      "observed":obs,"receipt_sha256":sha(receipt)},sort_keys=True))


if __name__ == "__main__":
    main()
