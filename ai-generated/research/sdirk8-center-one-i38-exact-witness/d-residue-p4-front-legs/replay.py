#!/usr/bin/env python3
"""Generate both P4 front vectors, three slots per component, with shared weights."""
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
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueDeckPushData.lean": "5cfe51be1374d83429224ef6e1981d88e511e2187225e499b0b82b6f9058ef75",
    "ai-generated/lean/RKCert/ReviewedNative/SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueQShortScalars.lean": "6d86c2443bec18257373d52c95928de8f7a75568ab1c09abef13086748e5cf0c"
}
BASE = "ai-generated/research/sdirk8-center-one-i38-exact-witness/"
D = "ai-generated/lean/RKCert/ReviewedNative/"
C = "SDIRK8CleanOpeningArchiveVerticalCenter1I38"
NS = "RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical"
LEAF = C + "ResidueDeckP4FrontData"
CAP = {"width":3,"front_slots":24,"weight_scalars":3,"model_mul":170,"bits":22,"output":8192}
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
    m=ModuleType("i38_p4_front_limbs")
    m.__file__=str(root/src)
    exec(compile(data[src],str(root/src),"exec"),m.__dict__)
    need(m.COUNT=={"model_mul":0,"scalar_bits":0,"digits":0},"no previous evaluator")
    m.LIMIT["model_mul"]=CAP["model_mul"]
    m.LIMIT["scalar_bits"]=CAP["bits"]

    def slot(a):
        need(type(a) in (list,tuple) and len(a)==3 and
             all(type(x) is int and 0<=x<P for x in a),"canonical cubic coefficient")
        return m.A(a)

    # Paid G¹/G²/G³ and paid q0/q1. Never evaluate a full power
    # bank, moments, a push, table or a previous candidate.
    text=data[D+C+"ResidueReplayData.lean"].decode()
    pfx="def i38ResidueReplayGPower : List (List I38ResidueTriple) := "
    need(text.count(pfx)==1,"power data field")
    tb=ast.literal_eval(text.split(pfx,1)[1].split("\n\ndef ",1)[0].strip())
    need(type(tb) is list and len(tb)==8 and all(type(x) is list and len(x)==5 for x in tb),
         "full bank dimensions, no extra arithmetic")
    need(m.json_data(tuple(slot(a) for a in tb[1]))==raw["G"],"same paid diagonal")
    G,G2,G3=(m.J(tuple(slot(a) for a in t[:CAP["width"]])) for t in tb[1:4])
    q0,q1=(m.J(tuple(slot(a) for a in t)) for t in raw["Q"][:2])
    need(len(q0.s)==3 and len(q1.s)==3,"exact q widths")
    u,one,two=m.AI(raw["opening"]),m.AI(1),m.AI(2)
    uu=u-one
    a0=two*u*u*uu
    a1=(-two)*u*(two*u-one)*(u-two)
    a2=two*uu*uu*(u-two)
    need(all(z.v[1:]==(0,0) for z in (a0,a1,a2)),"scalar clock weights")
    c0,c1,c2=(z.v[0] for z in (a0,a1,a2))
    front_false=(-G3.scale(c0),G2.scale(c0-c1),G.scale(c1-c2),G.const(c2))
    front_true=(-(q1*G2).scale(c0),(q0*G2).scale(c0)-(q1*G).scale(c1),
            (q0*G).scale(2*c1)-q1.scale(c2),q0.scale(3*c2))

    # Independently organize the same read as a raw head then a mark.
    U=G.const(raw["opening"])
    U1=U-G.const(1)
    U2=U-G.const(2)
    F=(G2*U*U*U1).scale(2),-(G*U*(U.scale(2)-G.const(1))*U2).scale(2),(U1*U1*U2).scale(2),G.const(0)
    H=G.const(0),F[0],F[1].scale(2),F[2].scale(3)
    front=(front_false,front_true)
    independent=(tuple(m.hop(G,F)),tuple(q0*h-q1*f for h,f in zip(H,F,strict=True)))
    need(m.json_data(independent)==m.json_data(front),"24 independent front scalar limbs")
    need(sum(len(v.s) for branch in front for v in branch)==CAP["front_slots"] and m.COUNT["digits"]==0,"scope")
    outsrc=("module\n\npublic import RKCert.ReviewedNative."+C+"ResidueReplayData\n\n"
            "@[expose] public section\n\n/-! Both front vectors: compact cubic data only; no theorem. -/\nnamespace "+NS+"\n\n"
            "def i38ResidueP4FrontWeights : List ℕ := "+json.dumps([c0,c1,c2])+"\n\n"
            "def i38ResidueP4FrontLegs : List (List (List I38ResidueTriple)) := "+m.lean_list(front)+"\n\n"
            "end "+NS+"\n").encode()
    order=(sha256(outsrc).hexdigest()+"  "+D+LEAF+".lean\n").encode()
    rec=(json.dumps({"schema":1,"pins":PINS,"caps":CAP,"counts":m.COUNT,
      "front_legs":m.json_data(front),"weights":[c0,c1,c2],
      "lean_sha256":sha256(outsrc).hexdigest(),"order_sha256":sha256(order).hexdigest()},
      sort_keys=True,indent=2)+"\n").encode()
    need(max(len(outsrc),len(rec))<=CAP["output"],"bounded output")
    out.mkdir(exist_ok=False)
    (out/(LEAF+".lean")).write_bytes(outsrc)
    (out/"order.sha256").write_bytes(order)
    (out/"receipt.json").write_bytes(rec)
    print("P4 both front vectors, three slots per leg; receipt "+sha256(rec).hexdigest())


if __name__=="__main__":
    main()
