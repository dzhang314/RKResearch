#!/usr/bin/env python3
"""Generate four three-slot P4 rear legs and two bump scalars only."""
import ast
from hashlib import sha256
import json
from pathlib import Path
from types import ModuleType
import sys

PINS = {
    "ai-generated/research/sdirk8-center-one-i38-exact-witness/d-residue-replay/center-one-d-residue-replay.py": "e5dbcc6d979c8c31ba0a4d448319c297cd58b02612604277f92a16609c62d1eb",
    "ai-generated/research/sdirk8-center-one-i38-exact-witness/d-residue-replay/receipt.json": "fa7e93e6de59bc8bd51f1d186446fcf7860046b0832db48e3ea7e1c0563d6c02",
    "ai-generated/research/sdirk8-center-one-i38-exact-witness/d-residue-deck-push/receipt.json": "6794cd66cdba76163de1f0a7e19bfeed8e08615b41e7f84ad97b6963ba099cbe",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueReplayData.lean": "3116750b82cfe10a67ee5638e7a8774834d444c096756a5e22aae087f5856383",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckP4Forms.lean": "37e19f98d77cf9245f4dee62e94433e56ec38e7bae56f2599868a13d549090de",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckP4Model.lean": "ed9a61efdceda75dd9f81cde2792e38f1e6d1e6341ad27bd90e4ad0dd6fd0cfb",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckPushData.lean": "5cfe51be1374d83429224ef6e1981d88e511e2187225e499b0b82b6f9058ef75"
}
BASE = "ai-generated/research/sdirk8-center-one-i38-exact-witness/"
D = "ai-generated/lean/RKCert/ReviewedNative/"
C = "SDIRK8CleanOpeningArchiveVerticalCenter1I38"
NS = "RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical"
LEAF = C + "ResidueDeckP4RearData"
CAP = {"width":3,"rear_slots":12,"bump_scalars":2,"model_mul":75,"bits":22,"output":8192}
P = 1031


def need(c, why):
    if not c:
        raise ValueError(why)


def pin(root, p, sha, cap):
    f = root / p
    need(f.is_file() and f.stat().st_size <= cap, f"{p}: size")
    b = f.read_bytes()
    need(sha256(b).hexdigest() == sha, f"{p}: SHA")
    return b


def main():
    need(len(sys.argv)==3,"usage: replay.py CHECKOUT ABSENT_OUTPUT")
    root,out=map(Path,sys.argv[1:])
    need(root.is_dir() and not out.exists() and not out.is_symlink(),"fresh output")
    need(out.parent.is_dir() and not out.resolve().is_relative_to(root.resolve()),"outside checkout")
    data={p:pin(root,p,h,65536) for p,h in PINS.items()}
    src=BASE+"d-residue-replay/center-one-d-residue-replay.py"
    raw=json.loads(data[BASE+"d-residue-replay/receipt.json"])
    push=json.loads(data[BASE+"d-residue-deck-push/receipt.json"])
    need(raw["field"]==P and raw["opening"]==559 and raw["monic_cubic"]==[849,677,798,1],
         "oriented cubic")
    need(raw["lean_sha256"]==PINS[D+C+"ResidueReplayData.lean"] and
         push["lean_sha256"]==PINS[D+C+"ResidueDeckPushData.lean"] and
         push["caps"]["width"]==CAP["width"],"recorded model identities")
    m=ModuleType("i38_p4_rear_limbs")
    m.__file__=str(root/src)
    exec(compile(data[src],str(root/src),"exec"),m.__dict__)
    need(m.COUNT=={"model_mul":0,"scalar_bits":0,"digits":0},"no previous evaluator")
    m.LIMIT["model_mul"]=CAP["model_mul"]
    m.LIMIT["scalar_bits"]=CAP["bits"]

    def slot(a):
        need(type(a) in (list,tuple) and len(a)==3 and
             all(type(x) is int and 0<=x<P for x in a),"canonical cubic coefficient")
        return m.A(a)

    # Read only the already-paid first, second and third powers' short prefixes.
    text=data[D+C+"ResidueReplayData.lean"].decode()
    pfx="def i38ResidueReplayGPower : List (List I38ResidueTriple) := "
    need(text.count(pfx)==1,"power data field")
    tb=ast.literal_eval(text.split(pfx,1)[1].split("\n\ndef ",1)[0].strip())
    need(type(tb) is list and len(tb)==8 and all(type(x) is list and len(x)==5 for x in tb),
         "full bank dimensions, no extra arithmetic")
    need(m.json_data(tuple(slot(a) for a in tb[1]))==raw["G"],"same source diagonal")
    G,G2,G3=(m.J(tuple(slot(a) for a in t[:CAP["width"]])) for t in tb[1:4])
    D0=slot(raw["D"])
    s=D0*D0
    s2=s*s
    z=m.AI(0)
    w=m.J((z,s,z))
    w2=m.J((z,z,s2))
    need((w*w).s==w2.s,"one compact bump-square check")
    short=(-(G3*w).scale(2)-(G3*w2).scale(4),
           -G2.scale(2)-(G2*w).scale(2)+(G2*w2).scale(6),
           G.scale(2)+(G*w).scale(4),-w2.scale(2))

    # Independent head/hop organization. Reuse the paid G²;
    # never compute or compare a new whole G²/G³ power tape.
    head=(G2*(w+w2.scale(2))).scale(2),G.scale(2)+(G*w).scale(4)-(G*w2).scale(2),-w2.scale(2),G.const(0)
    independently=m.hop(G,head)
    need(m.json_data(short)==m.json_data(independently),"12 independent scalar legs")
    need(sum(len(v.s) for v in short)==CAP["rear_slots"] and m.COUNT["digits"]==0,"scope")
    outsrc=("module\n\npublic import RKCert.ReviewedNative."+C+"ResidueReplayData\n\n"
            "@[expose] public section\n\n/-! Compact cubic data only; no theorem. -/\nnamespace "+NS+"\n\n"
            "def i38ResidueP4Slope : I38ResidueTriple := "+m.lean_list(s)+"\n\n"
            "def i38ResidueP4SlopeSquare : I38ResidueTriple := "+m.lean_list(s2)+"\n\n"
            "def i38ResidueP4RearLegs : List (List I38ResidueTriple) := "+m.lean_list(short)+"\n\n"
            "end "+NS+"\n").encode()
    order=(sha256(outsrc).hexdigest()+"  "+D+LEAF+".lean\n").encode()
    rec=(json.dumps({"schema":1,"pins":PINS,"caps":CAP,"counts":m.COUNT,
      "rear_legs":m.json_data(short),"slope":m.json_data(s),"slope_square":m.json_data(s2),
      "lean_sha256":sha256(outsrc).hexdigest(),"order_sha256":sha256(order).hexdigest()},
      sort_keys=True,indent=2)+"\n").encode()
    need(max(len(outsrc),len(rec))<=CAP["output"],"bounded output")
    out.mkdir(exist_ok=False)
    (out/(LEAF+".lean")).write_bytes(outsrc)
    (out/"order.sha256").write_bytes(order)
    (out/"receipt.json").write_bytes(rec)
    print("P4 four rear legs, three slots each; receipt "+sha256(rec).hexdigest())


if __name__=="__main__":
    main()
