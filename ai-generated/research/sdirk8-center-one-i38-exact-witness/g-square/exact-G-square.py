#!/usr/bin/env python3
"""Only the first shared width-five bank step, G^2. No moment or determinant."""
from hashlib import sha256
from pathlib import Path
from types import ModuleType
import json
import re
import sys

BASE = "30ffcf3603e65d8b6f5d893ce2c41ad8c88f2329"
PROJECT = "ai-generated/lean/RKCert/ReviewedNative"
PREFIX = "SDIRK8CleanOpeningArchiveVerticalCenter1"
MODEL = "ai-generated/research/sdirk8-center-one-b2-initial-q-exact-pilot/exact-b2-initial-q.py"
MODEL_SHA = "6acdbbbe51d151f910c9f2eb0140847c2c1939a7edbcbd45cf026ce07d7875eb"
WITNESS_SHA = "c9b8821389d290e451c46a89d39d6fb435d03f9a0ce5df82d8e3ebfc056e1aba"
PINS = {
    "A01SixModel": "eaaafb1c523818d9271ae1e572dd74ae9f3fd7b9ffec1d970de3692fd10cce3c",
    "A01Window": "8dc763b83c2077899eab1ad77f5c816294455804b88a3169167b180a99bb5cb8",
    "I38ScaleData": "d95c279ce3f90a499d71df711197880bb24f4001c4babee5a4696175f7e1aa28",
    "I38FiveData": "189093d276f5b987d35bcb07178031fff351e22b4047d0888fd96137763408a4",
    "I38FivePathInputs": "f3845841ca5ee780d7b984503fb1b5e0010fbbf749fac4b33c61f0e52d2d7968",
    "I38CofactorWindow": "5d728c10b558814a496b130718fc3bdb35a9f4162f2b393373ff841e50a17144",
}
EXPONENTS = (1, 95, 189, 283, 377)
WIDTH, CAP, BITS, MODEL_CAP, AUDIT_CAP = 5, 384, 6144, 32, 768
AUDIT = {"integer_mul": 0, "register_bits": 0}


def need(test, what):
    if not test:
        raise ValueError(what)


def pinned(path, digest, byte_cap):
    need(path.is_file() and path.stat().st_size <= byte_cap, f"{path.name}: size")
    data = path.read_bytes()
    need(sha256(data).hexdigest() == digest, f"{path.name}: SHA")
    return data


def flat(s):
    return re.sub(r"\s+", "", s)


def reg(x):
    bits = abs(x).bit_length()
    need(bits <= BITS, "independent register cap")
    AUDIT["register_bits"] = max(AUDIT["register_bits"], bits)
    return x


def mul(x, y):
    AUDIT["integer_mul"] += 1
    need(AUDIT["integer_mul"] <= AUDIT_CAP, "independent multiplication cap")
    return reg(x*y)


def independent_numerator(G, n, exponent, powers, cubic):
    # Accumulate each unordered time pair once in Z[x,u], without
    # using the helper's six-coordinate multiplication/reducer.
    raw = [[0]*3 for _ in range(5)]
    for i in range(n//2+1):
        j = n-i
        a, b = G[i], G[j]
        c = powers[exponent-a.e-b.e]
        for s, av in enumerate(a.c):
            for t, bv in enumerate(b.c):
                if av and bv:
                    row, col = s//2+t//2, s%2+t%2
                    product = mul(mul(av, bv), c)
                    raw[row][col] = reg(raw[row][col]+product)
                    if i != j:
                        raw[row][col] = reg(raw[row][col]+product)
    reduced = []
    for a, b, c in raw:
        reduced.append([reg(a+c), reg(b+c+c)])
    for idx in (4, 3):
        a, b = reduced[idx]
        reduced[idx] = [0, 0]
        for k, (c, d) in enumerate(cubic):
            ac, ad, bc, bd = mul(a, c), mul(a, d), mul(b, c), mul(b, d)
            r = reduced[idx-3+k]
            r[0] = reg(r[0]+ac+bd)
            r[1] = reg(r[1]+ad+bc+bd+bd)
    return tuple(v for row in reduced[:3] for v in row)


def lean_source(B, slots):
    data = ",\n  ".join(B.lean_slot(x) for x in slots)
    return """module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38CofactorWindow
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The first shared diagonal-power bank step. Five stock
integer checks, each one short convolution of exact input slots. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial
open VerticalCenter1Model (centerOneCubic)

def i38FiveGSquareData : Fin 5→A01Scaled := ![
  """ + data + """
]

def i38FiveGSquareBank : A01Window :=
  fun j=>if h : j < 5 then i38FiveGSquareData ⟨j,h⟩ else a01ScaledCast 0

private theorem i38_five_G_square_decision (j : Fin 5) :
    A01SameAtCommonScale ((a01WindowMul i38FiveGWindow i38FiveGWindow) j.val)
      (i38FiveGSquareData j) := by
  fin_cases j <;> unfold A01SameAtCommonScale <;> decide

variable {R : Type*} [CommRing R]

theorem i38_power_bank_step_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    (P : R[X]) (k : ℕ) (prev next : A01Window)
    (fit : A01WindowFits a u w 5 prev (P^k))
    (diag : A01WindowFits a u w 5 i38FiveGWindow P)
    (check : ∀ j < 5,A01SameAtCommonScale ((a01WindowMul prev i38FiveGWindow) j) (next j)) :
    A01WindowFits a u w 5 next (P^(k+1)) := by
  have f:=a01_window_mul_fits a u w inverse clean cubic fit diag
  rw [pow_succ]
  intro j hj
  exact (a01_same_at_common_scale_read a u w inverse clean cubic _ _ (check j hj)).symm.trans
    (f j hj)

theorem i38_five_G_square_bank_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) :
    A01WindowFits a u w 5 i38FiveGSquareBank ((centerOneI38FiveDiagonal a u w)^2) := by
  let G:=centerOneI38FiveDiagonal a u w
  have g : A01WindowFits a u w 5 i38FiveGWindow G :=
    i38_five_path_window_fits a u w inverse clean cubic 0
  have p : A01WindowFits a u w 5 i38FiveGWindow (G^1) := by rw [pow_one]; exact g
  apply i38_power_bank_step_fits a u w inverse clean cubic G 1 i38FiveGWindow _ p g
  intro j hj
  simpa only [i38FiveGSquareBank,dif_pos hj] using i38_five_G_square_decision ⟨j,hj⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
"""


def main():
    need(len(sys.argv)==4, "usage: exact-G-square.py <repo> <witness-receipt> <absent-output>")
    repo, witness, out = map(Path, sys.argv[1:])
    need(repo.is_dir() and not out.exists() and not out.is_symlink(), "fresh output")
    need(not out.resolve().is_relative_to(repo.resolve()), "output outside checkout")
    sys.set_int_max_str_digits(2200)
    files = {name: pinned(repo/PROJECT/(PREFIX+name+".lean"), digest, 65536)
             for name, digest in PINS.items()}
    rec = json.loads(pinned(witness, WITNESS_SHA, 2*1024**2))
    helper = pinned(repo/MODEL, MODEL_SHA, 65536)
    B = ModuleType("pinned_i38_g_square_helper")
    B.__file__ = str(repo/MODEL)
    sys.modules[B.__name__] = B
    exec(compile(helper, B.__file__, "exec"), B.__dict__)
    need(B.D == 1470 and B.COUNT["model_mul"] == 0, "graded model")
    B.CUBIC = ((1470**2*268,-1470**2*111),(-1470*1785,1470*735),(2880,-1080))
    B.MAX_D_POWER, B.MAX_BITS, B.MAX_MUL = CAP, BITS, MODEL_CAP
    B.POW = tuple(1470**k for k in range(CAP+1))

    def decode(o, e):
        need(o["exponent"] == e and len(o["numerator"]) == 6, "literal scale and six slots")
        need(all(type(x) is str and len(x) <= 1852 and re.fullmatch(r"-?(0|[1-9][0-9]*)", x)
                 for x in o["numerator"]), "canonical decimal bound")
        return B.E(B.vals(tuple(int(x) for x in o["numerator"])), e)

    prior = tuple(decode(o, e) for o, e in zip(rec["candidate_G"][:WIDTH], EXPONENTS, strict=True))
    d = decode(rec["raw_D"], 47)
    need(flat(files["I38ScaleData"].decode()).count(flat(B.lean_slot(d))) == 1, "literal paid d")
    need(all(flat(files["I38FiveData"].decode()).count(flat(B.lean_slot(z))) == 1 for z in prior[2:]),
         "literal paid G2/G3/G4")
    a = B.E(B.X, 1)
    g1 = (a*a)*(d*d)
    need(B.equal(a, prior[0], CAP) and B.equal(g1, prior[1], CAP), "stock G0 and G1 fit")
    G = (a, g1)+prior[2:]
    sq = []
    for n in range(WIDTH):
        z = B.E(B.ZERO)
        for j in range(n+1):
            z = z + G[j]*G[n-j]
        e = max(G[j].e+G[n-j].e for j in range(n+1))
        need(e <= CAP, "independent slot exponent")
        need(z.at(e) == independent_numerator(G, n, e, B.POW, B.CUBIC),
             "symmetric unreduced convolution versus six-coordinate square")
        sq.append(z)

    module = PREFIX+"I38GPowerSquare.lean"
    source = lean_source(B, sq).encode()
    source_sha = sha256(source).hexdigest()
    order = f"{source_sha}  {PROJECT}/{module}\n".encode()
    receipt = {
        "baseline": BASE, "source_pins": PINS, "helper_sha256": MODEL_SHA,
        "witness_receipt_sha256": WITNESS_SHA, "source_sha256": source_sha,
        "order_sha256": sha256(order).hexdigest(), "generator_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "scope": "G^2 only, five temporal slots, independent unreduced convolution; no moment or determinant",
        "input_exponents": [z.e for z in G],
        "square": [B.slot(z) for z in sq],
        "arithmetic": B.COUNT, "independent": AUDIT,
        "caps": {"temporal_slots": WIDTH, "max_power": CAP, "register_bits": BITS,
                 "model_mul": MODEL_CAP, "independent_integer_mul": AUDIT_CAP},
    }
    data = (json.dumps(receipt, indent=2, sort_keys=True)+"\n").encode()
    need(len(source) <= 96*1024 and len(data) <= 96*1024, "emitted byte caps")
    out.mkdir()
    (out/module).write_bytes(source)
    (out/"source.order").write_bytes(order)
    (out/"receipt.json").write_bytes(data)
    print("G^2 only: five exact slots agree with the independent unreduced square")
    print(f"source={source_sha} order={sha256(order).hexdigest()} receipt={sha256(data).hexdigest()}")


if __name__ == "__main__":
    main()
