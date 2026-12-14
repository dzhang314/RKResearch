#!/usr/bin/env python3
"""Replay the primitive Ga-pair Lean source or JSON with the pinned centered arithmetic.

The self-contained original at f17e47dd51dc1240537c153203d6f161e0a911dd
remains the generator for the historical replay.
"""
import hashlib, json, re, sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("do not use Python -O")
if len(sys.argv) not in (2, 3) or (len(sys.argv) == 3 and sys.argv[2] != "--json"):
    raise SystemExit("usage: export-a-pair-chain.py DATA.lean [--json]")

source = Path(__file__).resolve().with_name("export-primitive-centered-arms.py")
core = source.read_bytes()
if hashlib.sha256(core).hexdigest() != "c4fd4b46ad7a15cf2bb9dcb94d4dd315dcb05516a5410fb6f9aa86d34d40afe2":
    raise RuntimeError("unexpected SHA-256 for the centered arm exporter")
A = {"__file__": str(source), "__name__": "_pinned_centered_arm_pair"}
exec(compile(core, str(source), "exec"), A)
P, D, t = A["inputs"](Path(sys.argv[1]))
_, _, _, pair, _ = A["make"](P, D, t["a"], "a")

# The shared exporter checks the pair itself and the tail's negative control.
# This entry point also keeps the original pair-specific negative control.
left, right, result = pair["rows"]
_, p = A["unpack"](left["value"])
_, q = A["unpack"](right["value"])
_, r = A["unpack"](result["value"])
w, k, qs = result["check"]["mul"]
Z, pack, norm = A["Z"], A["pack"], A["norm"]
k, quotient = int(k), Z(list(map(int, qs)))
assert w == 1280
B = 1 << w
bad = r+Z([B,-1])
assert pack(k*bad,w) == pack(k*r,w)
assert norm(p)*norm(q)+k*norm(bad)+norm(P)*norm(quotient) >= B
assert (p*q-k*bad)%P == Z([-k*B,k])

v = pair["verified"]
raw = A["js"](pair | {
    "neg_control":{"row":2,"remainder_delta":["2^1280","-1"]},
    "verified":{"addition_cost_bits":[q["cost_bits"] for q in v[:2]],
        "packing_width":v[2]["width"],"product_cost_bits":v[2]["cost_bits"]}})

if len(sys.argv) == 3:
    sys.stdout.buffer.write(raw)
    raise SystemExit(0)

pin = "5ddbdbc7b8f3f449e944c9c8a2f4f35b62faa25b38709a2b54bf6748afc3ecfa"
assert len(raw) == 33323 and hashlib.sha256(raw).hexdigest() == pin
p = json.loads(raw)
assert p["format"] == "scaled-residue-chain-1" and p["degree"] == 28
assert p["program"] == [["lin",0,2,"1","-1"],["lin",1,2,"1","-1"],["mul",3,4]]
a, b, c = p["rows"]

def integer(d):
    assert type(d) is str and re.fullmatch(r"0|-?[1-9][0-9]*",d)
    return d

def coeffs(ds, n):
    assert len(ds)==n
    return "[\n  "+",\n  ".join(map(integer,ds))+"\n]"

def value(name, row):
    scale, ds = row["value"]
    return f"def {name} : Value := ⟨{integer(scale)}, {coeffs(ds,28)}⟩\n\n"

def lin(name, row):
    assert set(row["check"]) == {"lin"} and len(row["check"]["lin"])==4
    args = " ".join("("+integer(d)+")" for d in row["check"]["lin"])
    return f"def {name} : Witness := .lin {args}\n\n"

assert set(c["check"])=={"mul"}
w,k,q=c["check"]["mul"]
assert w==1280
head=f"""module

public import RKCert.ReviewedNative.PackedScaledResidueChain

@[expose] public section

/-! Generated from {pin}. Do not track this file. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveAPairChain

open IntegerPolyRootReplay IntegerPolyRootReplay.ScaledResidueChain

"""
end="end RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveAPairChain\n"
print(head+value("leftOut",a)+lin("leftWitness",a)+
      value("rightOut",b)+lin("rightWitness",b)+value("pairOut",c)+
      f"def productContent : Int := {integer(k)}\n\n"+
      f"def productQuotient : ZP := {coeffs(q,27)}\n\n"+end,end="")
