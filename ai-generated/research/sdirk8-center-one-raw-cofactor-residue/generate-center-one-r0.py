#!/usr/bin/env python3
"""One held center-one raw R0 carry only; no H1, R1/R2, or minor."""
import ast
import hashlib
import itertools
import json
import re
import sys
from pathlib import Path

P = 1031
B = 1 << 48
MAX_SLOTS = 27
MAX_BITS = 1408
PREFIX = "SDIRK8CleanOpeningArchiveVerticalCenter1"
OUT_LEAN = PREFIX + "RawR0Residue.lean"
SRC_REL = Path("ai-generated/lean/RKCert/ReviewedNative")
PINS = {
    PREFIX + "Column1Residue.lean": "032fe8942dac98053f7e3778b2ec37aea9225c2472719370a76874a5b6f3b156",
    PREFIX + "Column2Residue.lean": "e0b39a723da51ab16bf92af19cbf07fb6f3fa61321eb7dbff089c55b5ae4f609",
    PREFIX + "Column3AResidue.lean": "62c79b9772cc1c8aa7c74e7209a763bae7f339cd3b846cd1058403ed4867a9c4",
    PREFIX + "Column3TailResidue.lean": "1f786e80816685d6ea82cdcd40400a3df7ffe49053f0a0568ad62f9682e2bed1",
    PREFIX + "ColumnCollect.lean": "af61b3f66e2a5949dc1807e9250bcdc2a5ccb1bb929c04bc9a37e91db89b2571",
    PREFIX + "CompactCofactors.lean": "4d531a5512997973368f4497d1d6547bd4e6a48ae4eafc8306959dd020af7308",
    "SDIRK8CleanOpeningArchiveSparseIntegerWedgeRead.lean":
        "8b17408509ee19d092d648840b1d06ac7ca17e6e516a109ffdedc79b7a35d1ad",
    "IntegerPackedExprEquality.lean":
        "6e535e8654cdabea58bce606862db5b9eb944a9d2fcf93b5a6f99393d52212ed",
    "SDIRK8CleanOpeningArchiveVerticalCenter2RawR2.lean":
        "77e8bcd748de11e99f958caf8fa0670529c33e7417c7dcfab0d1b8cdc995ff81",
}

SOURCE = """module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1ColumnCollect
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1CompactCofactors
public import RKCert.ReviewedNative.IntegerPackedExprEquality

@[expose] public section

/-! One actual raw center-one cofactor from the three already
checked compact columns. The signed carry only uses 1031, not
the complement modulus or any cofactor pivot. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open VerticalCenter2Coefficients (prime_int_zero)

def centerOneR0Residue : ZP := {RESIDUE}
private def r0Carry : ZP := {CARRY}

private theorem center_one_r0_check :
    equalCheck {BASE} (centerOneCompactRawThree centerOneAllColumnResidues (0:Fin 3))
      (.plus (.atom centerOneR0Residue) (.coeff 1031 (.atom r0Carry)))=true := by
  decide

theorem actual_center_one_raw_r0_residue {{R : Type*}} [CommRing R]
    (f : PointField→+*R) (g : R) :
    archiveRawNormalizedR g (559:R) (1:R) 0=eval centerOneR0Residue g := by
  have read : Packing.read g (centerOneCompactRawThree centerOneAllColumnResidues (0:Fin 3))=
      eval centerOneR0Residue g := by
    simpa only [Packing.read,prime_int_zero f,zero_mul,add_zero] using eq_of_packed g center_one_r0_check
  exact (actual_center_one_compact_raw_three_of_fit g centerOneAllColumnResidues
    (actual_center_one_all_entries f g) 0).trans read

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
"""


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def literals(text, name):
    matches = re.findall(rf"^def {name} : [^\n]+ := !?(\[[^\n]*\])$", text, re.M)
    require(len(matches) == 1, "not exactly one literal: " + name)
    return ast.literal_eval(matches[0])


def check_vector(v, n):
    require(isinstance(v, list) and len(v) == n, "column slot mismatch")
    require(all(type(a) is int and 0 <= a < P for a in v), "column outside prime bounds")


def add_mod(a, b, sign=1):
    return [((a[i] if i < len(a) else 0) + sign * (b[i] if i < len(b) else 0)) % P
            for i in range(max(len(a), len(b)))]


def mul_mod(a, b):
    size = len(a) + len(b) - 1
    require(1 <= size <= MAX_SLOTS, "modular polynomial product exceeded slot cap")
    out = [0] * size
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = (out[i + j] + x * y) % P
    return out


def det_mod_coeff(a, b, c):
    t0 = mul_mod(a[0], add_mod(mul_mod(b[1], c[2]), mul_mod(b[2], c[1]), -1))
    t1 = mul_mod(b[0], add_mod(mul_mod(a[1], c[2]), mul_mod(a[2], c[1]), -1))
    t2 = mul_mod(c[0], add_mod(mul_mod(a[1], b[2]), mul_mod(a[2], b[1]), -1))
    r = add_mod(add_mod(t0, t1, -1), t2)
    while len(r) > 1 and r[-1] == 0:
        r.pop()
    return r


def eval_mod(v, x):
    z = 0
    for a in reversed(v):
        z = (z * x + a) % P
    return z


def det_mod_point(cols, x):
    m = [[eval_mod(v, x) for v in col] for col in cols]
    total = 0
    for order in itertools.permutations(range(3)):
        inversions = sum(order[i] > order[j] for i in range(3) for j in range(i + 1, 3))
        signed = (-1 if inversions % 2 else 1)
        total += signed * m[0][order[0]] * m[1][order[1]] * m[2][order[2]]
    return total % P


def limited(n):
    require(abs(n).bit_length() <= MAX_BITS, "packed integer exceeded bit cap")
    return n


def packed(v):
    require(len(v) <= MAX_SLOTS, "packing exceeded slot cap")
    z = 0
    for a in reversed(v):
        z = limited(B * z + a)
    return z


def det_factored(a, b, c):
    t0 = limited(a[0] * limited(limited(b[1] * c[2]) - limited(b[2] * c[1])))
    t1 = limited(b[0] * limited(limited(a[1] * c[2]) - limited(a[2] * c[1])))
    t2 = limited(c[0] * limited(limited(a[1] * b[2]) - limited(a[2] * b[1])))
    return limited(limited(t0 - t1) + t2)


def determinant_weight(a, b, c):
    return (a[0] * (b[1] * c[2] + b[2] * c[1])
            + b[0] * (a[1] * c[2] + a[2] * c[1])
            + c[0] * (a[1] * b[2] + a[2] * b[1]))


def signed_digits(z):
    v = []
    while z and len(v) < MAX_SLOTS:
        z, r = divmod(z, B)
        require(r != B // 2, "ambiguous signed radix digit")
        if r > B // 2:
            z += 1
            r -= B
        v.append(r)
    require(z == 0, "signed carry exceeded slot cap")
    return v


def main():
    require(len(sys.argv) == 3, "usage: generate.py ROOT ABSENT_OUTPUT_DIR")
    root = Path(sys.argv[1]).resolve(strict=True)
    raw_out = Path(sys.argv[2])
    require(raw_out.is_absolute() and raw_out.name not in ("", ".", ".."), "output must be absolute")
    out = raw_out.parent.resolve(strict=True) / raw_out.name
    require(root != out and root not in out.parents, "output may not be inside source checkout")
    require(not out.exists() and not out.is_symlink(), "output must be absent")
    files = {}
    for name, pin in PINS.items():
        b = (root / SRC_REL / name).read_bytes()
        require(sha(b) == pin, "source pin mismatch: " + name)
        files[name] = b.decode("utf-8")
    c1 = literals(files[PREFIX + "Column1Residue.lean"], "centerOneColumn1Residues")
    c2 = literals(files[PREFIX + "Column2Residue.lean"], "centerOneColumn2Residues")
    c3a = literals(files[PREFIX + "Column3AResidue.lean"], "centerOneC3AResidue")
    tail = literals(files[PREFIX + "Column3TailResidue.lean"], "centerOneColumn3TailResidues")
    require(len(c1) == 3 and len(c2) == 3 and len(tail) == 2, "column arity mismatch")
    cols = [c1, c2, [c3a, *tail]]
    for col, lens in zip(cols, ((11, 10, 10), (9, 8, 8), (9, 8, 8))):
        for entry, n in zip(col, lens):
            check_vector(entry, n)

    residue = det_mod_coeff(*cols)
    require(1 <= len(residue) <= MAX_SLOTS, "residue outside slot cap")
    for j in range(MAX_SLOTS):
        require(eval_mod(residue, j) == det_mod_point(cols, j), "independent scalar mismatch")
    values = [[packed(v) for v in col] for col in cols]
    raw_value = det_factored(*values)
    residue_value = packed(residue)
    quotient, excess = divmod(limited(raw_value - residue_value), P)
    require(excess == 0, "packed difference is not divisible by the prime")
    carry = signed_digits(quotient)
    require(raw_value == limited(residue_value + limited(P * packed(carry))), "exact packing mismatch")
    weights = [[sum(abs(a) for a in v) for v in col] for col in cols]
    ew = determinant_weight(*weights)
    bound = ew + sum(abs(a) for a in residue) + P * sum(abs(a) for a in carry)
    require(ew <= 6 * (11 * 1030) ** 3 and bound < B, "packed strict norm bound failed")

    lean = SOURCE.format(RESIDUE=str(residue), CARRY=str(carry), BASE=B).encode("utf-8")
    lean_sha = sha(lean)
    order = f"{lean_sha}  {OUT_LEAN}\n".encode("utf-8")
    receipt = {
        "target": "raw R0 (positive determinant of actual columns 1, 2, 3) modulo 1031",
        "source_pins": PINS, "column_slot_lengths": [[len(v) for v in col] for col in cols],
        "points": MAX_SLOTS, "residue": residue, "signed_carry": carry,
        "slot_cap": MAX_SLOTS, "packed_bit_cap": MAX_BITS,
        "packed_bit_lengths": [abs(raw_value).bit_length(), abs(residue_value).bit_length(),
                               abs(quotient).bit_length()],
        "radix": B, "expression_weight": ew, "strict_total_weight": bound,
        "lean_file": OUT_LEAN, "lean_sha256": lean_sha, "order_sha256": sha(order),
    }
    payload = (json.dumps(receipt, sort_keys=True, indent=2) + "\n").encode("utf-8")
    out.mkdir(exist_ok=False)
    (out / OUT_LEAN).write_bytes(lean)
    (out / "LEAN-ORDER.sha256").write_bytes(order)
    (out / "receipt.json").write_bytes(payload)
    print(json.dumps({"lean_sha256": lean_sha, "order_sha256": sha(order), "receipt_sha256": sha(payload),
                      "points": MAX_SLOTS, "residue_slots": len(residue), "carry_slots": len(carry)},
                     sort_keys=True))


if __name__ == "__main__":
    main()
