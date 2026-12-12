#!/usr/bin/env python3
"""One center-one middle denominator z3; prime coefficient carry only."""
import ast
import hashlib
import json
import re
import sys
from pathlib import Path

P = 1031
B = 1 << 36
SLOTS = 33
BITS = 1280
PREFIX = "SDIRK8CleanOpeningArchiveVerticalCenter1"
SRC_REL = Path("ai-generated/lean/RKCert/ReviewedNative")
OUT_LEAN = PREFIX + "MiddleZ3Residue.lean"
PINS = {
    PREFIX + "Column0Residue.lean": "d38d596ba86e9a0a370d37ad33dba9a02c6074bf9f71fc67f2439b9e4d962adf",
    PREFIX + "Column1Residue.lean": "032fe8942dac98053f7e3778b2ec37aea9225c2472719370a76874a5b6f3b156",
    PREFIX + "Column3AResidue.lean": "62c79b9772cc1c8aa7c74e7209a763bae7f339cd3b846cd1058403ed4867a9c4",
    PREFIX + "ColumnCollect.lean": "af61b3f66e2a5949dc1807e9250bcdc2a5ccb1bb929c04bc9a37e91db89b2571",
    PREFIX + "RawR0Residue.lean": "13d9747e02e588b87b44ac5296102320bfa368fe478f14b2e7369741ec30ecac",
    PREFIX + "RawR2Residue.lean": "2eee144f3ad046fdc4dec92d62e807ea357706666503c3c6df7cead8609dfe99",
    PREFIX + "RawCollect.lean": "935fc01667dddd4d08a231c55c44f151de9f598432ee4fa31055d565630e7d91",
    PREFIX + "MiddlePairs.lean": "1b2309c99ef076da8bdc99ef0a5978495e6c36a34d4e69800d076c75168d74cf",
    PREFIX + "MiddlePaidRead.lean": "241aac976f8c76abef8fa531c4ade0e36a5238147ded675809143a6db6bbf49a",
    "IntegerPackedExprEquality.lean": "6e535e8654cdabea58bce606862db5b9eb944a9d2fcf93b5a6f99393d52212ed",
    "SDIRK8CleanOpeningArchiveVerticalCenter2RawR2.lean":
        "77e8bcd748de11e99f958caf8fa0670529c33e7417c7dcfab0d1b8cdc995ff81",
}

SOURCE = """module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1MiddlePaidRead

@[expose] public section

/-! One actual middle denominator at center one, using only a
coefficient carry modulo 1031. No complement-root hypothesis. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def centerOneMiddleZ3Residue : ZP := {RESIDUE}
private def z3Carry : ZP := {CARRY}

private theorem center_one_z3_packed :
    equalCheck {BASE} centerOnePaidMiddleZ3Expr
      (.plus (.atom centerOneMiddleZ3Residue) (.coeff 1031 (.atom z3Carry)))=true := by
  decide

theorem actual_center_one_middle_z3_residue {{R : Type*}} [CommRing R]
    (f : PointField→+*R) (g : R) :
    (archiveRawReducedDeck g (559:R) (1:R) 3).z=eval centerOneMiddleZ3Residue g :=
  actual_center_one_paid_middle_z3_of_carry f g centerOneMiddleZ3Residue z3Carry center_one_z3_packed

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
"""


def require(ok, why):
    if not ok:
        raise ValueError(why)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def literal(text, name, size, from_first=False):
    field = (r"!\[(\[[^\[\]\n]*\])" if from_first else r"(\[[^\[\]\n]*\])$")
    matches = re.findall(rf"^def {name} : [^\n]+ := " + field, text, re.M)
    require(len(matches) == 1, "cannot isolate one literal " + name)
    data = ast.literal_eval(matches[0])
    require(isinstance(data, list) and len(data) == size, "literal slot mismatch " + name)
    require(all(type(n) is int and 0 <= n < P for n in data), "literal outside prime range " + name)
    return data


def residue_of_two_products(r0, a1, r2, a3):
    res = [0] * SLOTS
    for cofactor, column in ((r0, a1), (r2, a3)):
        require(len(cofactor) + len(column) - 1 == SLOTS, "unexpected input degree cap")
        for i, x in enumerate(cofactor):
            for j, y in enumerate(column):
                res[i + j] = (res[i + j] - x * y) % P
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def at_prime_point(v, x):
    h = 0
    for c in reversed(v):
        h = (x * h + c) % P
    return h


def bound_bits(v):
    require(abs(v).bit_length() <= BITS, "packed integer exceeds bit cap")
    return v


def pack(v):
    require(len(v) <= SLOTS, "packed coefficient list exceeds slot cap")
    h = 0
    for c in reversed(v):
        h = bound_bits(B * h + c)
    return h


def balanced(z):
    v = []
    while z and len(v) < SLOTS:
        z, digit = divmod(z, B)
        require(digit != B // 2, "unbalanced boundary digit")
        if digit > B // 2:
            z += 1
            digit -= B
        v.append(digit)
    require(z == 0, "carry exceeds slot cap")
    return v


def main():
    require(len(sys.argv) == 3, "usage: generate-center-one-z3.py ROOT ABSENT_OUTPUT_DIR")
    root = Path(sys.argv[1]).resolve(strict=True)
    raw_out = Path(sys.argv[2])
    require(raw_out.is_absolute() and raw_out.name not in ("", ".", ".."), "output must be absolute")
    out = raw_out.parent.resolve(strict=True) / raw_out.name
    require(root != out and root not in out.parents, "output may not be inside source checkout")
    require(not out.exists() and not out.is_symlink(), "output must be absent")
    files = {}
    for name, pin in PINS.items():
        blob = (root / SRC_REL / name).read_bytes()
        require(sha(blob) == pin, "source pin mismatch: " + name)
        files[name] = blob.decode("utf-8")

    require(".coeff (-1) (r 0 ⊠ centerOneMiddleEntry C 1 0 ⊞ r 2 ⊠ centerOneMiddleEntry C 3 0)" in
            files[PREFIX + "MiddlePairs.lean"], "middle Z3 sign/index identity mismatch")
    require("centerOneMiddleZ3 centerOneAllColumnResidues centerOnePaidRawExpr" in
            files[PREFIX + "MiddlePaidRead.lean"], "paid middle Z3 ingress mismatch")

    r0 = literal(files[PREFIX + "RawR0Residue.lean"], "centerOneR0Residue", 23)
    r2 = literal(files[PREFIX + "RawR2Residue.lean"], "centerOneR2Residue", 25)
    a1 = literal(files[PREFIX + "Column1Residue.lean"], "centerOneColumn1Residues", 11, True)
    a3 = literal(files[PREFIX + "Column3AResidue.lean"], "centerOneC3AResidue", 9)
    residue = residue_of_two_products(r0, a1, r2, a3)
    require(1 <= len(residue) <= SLOTS, "residue outside slot cap")
    for x in range(SLOTS):
        point = (-at_prime_point(r0, x) * at_prime_point(a1, x)
                 - at_prime_point(r2, x) * at_prime_point(a3, x)) % P
        require(at_prime_point(residue, x) == point, "independent signed scalar mismatch")

    expr = bound_bits(-bound_bits(bound_bits(pack(r0) * pack(a1)) + bound_bits(pack(r2) * pack(a3))))
    rvalue = pack(residue)
    q, excess = divmod(bound_bits(expr - rvalue), P)
    require(excess == 0, "packed difference not divisible by 1031")
    carry = balanced(q)
    require(expr == bound_bits(rvalue + bound_bits(P * pack(carry))), "exact packed identity mismatch")
    expr_weight = sum(r0) * sum(a1) + sum(r2) * sum(a3)
    weight = expr_weight + sum(residue) + P * sum(map(abs, carry))
    require(expr_weight <= (23 * 11 + 25 * 9) * 1030 ** 2 and weight < B, "strict L1 bound failed")

    lean = SOURCE.format(RESIDUE=str(residue), CARRY=str(carry), BASE=B).encode("utf-8")
    lean_sha = sha(lean)
    order = f"{lean_sha}  {OUT_LEAN}\n".encode("utf-8")
    receipt = {
        "target": "actual middle Z3 = -(R0*C1.a + R2*C3.a), modulo 1031 only",
        "source_pins": PINS, "parsed_slots_R0_C1a_R2_C3a": [len(r0), len(a1), len(r2), len(a3)],
        "points": SLOTS, "residue": residue, "signed_carry": carry, "slot_cap": SLOTS,
        "packed_bit_cap": BITS, "packed_bit_lengths": [abs(expr).bit_length(), abs(rvalue).bit_length(),
                                                       abs(q).bit_length()],
        "radix": B, "expression_weight": expr_weight, "strict_total_weight": weight,
        "lean_file": OUT_LEAN, "lean_sha256": lean_sha, "order_sha256": sha(order),
    }
    payload = (json.dumps(receipt, sort_keys=True, indent=2) + "\n").encode("utf-8")
    out.mkdir(exist_ok=False)
    (out / OUT_LEAN).write_bytes(lean)
    (out / "LEAN-ORDER.sha256").write_bytes(order)
    (out / "receipt.json").write_bytes(payload)
    print(json.dumps({"lean_sha256": lean_sha, "order_sha256": sha(order),
                      "receipt_sha256": sha(payload), "points": SLOTS,
                      "residue_slots": len(residue), "carry_slots": len(carry)},
                     sort_keys=True))


if __name__ == "__main__":
    main()
