#!/usr/bin/env python3
"""Choose only rear4 (Z4 + X4) or front3 (X3). No suffix or minor."""
import ast
import hashlib
import json
import re
import sys
from pathlib import Path

P = 1031
PF = "SDIRK8CleanOpeningArchiveVerticalCenter1"
SRC = Path("ai-generated/lean/RKCert/ReviewedNative")
BASE_PINS = {
    PF + "MiddleNumeratorRead.lean": "686e3e34aec77ce6fb0e055eaee95fa31aaee7eee01c16016b18f47c6cec5009",
    PF + "MiddlePaidRead.lean": "241aac976f8c76abef8fa531c4ade0e36a5238147ded675809143a6db6bbf49a",
    PF + "MiddlePairs.lean": "1b2309c99ef076da8bdc99ef0a5978495e6c36a34d4e69800d076c75168d74cf",
    PF + "RawCollect.lean": "935fc01667dddd4d08a231c55c44f151de9f598432ee4fa31055d565630e7d91",
    PF + "RawR0Residue.lean": "13d9747e02e588b87b44ac5296102320bfa368fe478f14b2e7369741ec30ecac",
    PF + "ColumnCollect.lean": "af61b3f66e2a5949dc1807e9250bcdc2a5ccb1bb929c04bc9a37e91db89b2571",
    PF + "Column2Residue.lean": "e0b39a723da51ab16bf92af19cbf07fb6f3fa61321eb7dbff089c55b5ae4f609",
    PF + "Column3TailResidue.lean": "1f786e80816685d6ea82cdcd40400a3df7ffe49053f0a0568ad62f9682e2bed1",
    "IntegerPackedExprEquality.lean": "6e535e8654cdabea58bce606862db5b9eb944a9d2fcf93b5a6f99393d52212ed",
}
REAR_PINS = {
    PF + "RawR1Residue.lean": "9fb12fd0ab585ff74a901a610e8beebff46ac2e02c3d560a70cc8f6c99e37162",
    PF + "Column3AResidue.lean": "62c79b9772cc1c8aa7c74e7209a763bae7f339cd3b846cd1058403ed4867a9c4",
}
FRONT_PINS = {
    PF + "RawR2Residue.lean": "2eee144f3ad046fdc4dec92d62e807ea357706666503c3c6df7cead8609dfe99",
    PF + "Column0Residue.lean": "d38d596ba86e9a0a370d37ad33dba9a02c6074bf9f71fc67f2439b9e4d962adf",
    PF + "Column1Residue.lean": "032fe8942dac98053f7e3778b2ec37aea9225c2472719370a76874a5b6f3b156",
    PF + "MiddleZ3Residue.lean": "8e7126af3d597ac48f239d1847c43339e778558c42e2054a8205c83cea0dbd3e",
    PF + "H1Factor.lean": "083e434d6ba347342e10a2dcad15277db404554a7d2af915b91f3a9821a27d11",
    "SDIRK8CleanOpeningArchiveQ0Factor.lean":
        "e95abbc41e3f05854fdb911efea42de77dc48349b94f4903ca89883bbeb45283",
}
NS = "RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse"

REAR = """module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1MiddleNumeratorRead

@[expose] public section

/-! Two individual prime carries for the actual rear middle pair,
with the second read reusing the checked first denominator. -/
namespace {ns}
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def centerOneMiddleZ4Residue : ZP := {zr}
def centerOneMiddleX4Residue : ZP := {xr}
private def z4Carry : ZP := {zk}
private def x4Carry : ZP := {xk}

private theorem z4_check :
    equalCheck {radix} centerOnePaidMiddleZ4Expr
      (.plus (.atom centerOneMiddleZ4Residue) (.coeff 1031 (.atom z4Carry)))=true := by
  decide

theorem actual_center_one_middle_z4_residue {{R : Type*}} [CommRing R]
    (f : PointField→+*R) (g : R) :
    (archiveRawReducedDeck g (559:R) (1:R) 4).z=eval centerOneMiddleZ4Residue g :=
  (actual_center_one_paid_middle_z4_read f g).trans
    (center_one_middle_read_of_prime_carry f g centerOnePaidMiddleZ4Expr
      centerOneMiddleZ4Residue z4Carry z4_check)

private def x4Expr : Expr := centerOnePaidMiddleX4WithZ (.atom centerOneMiddleZ4Residue)

private theorem x4_check :
    equalCheck {radix} x4Expr
      (.plus (.atom centerOneMiddleX4Residue) (.coeff 1031 (.atom x4Carry)))=true := by
  decide

theorem actual_center_one_middle_x4_residue {{R : Type*}} [CommRing R]
    (f : PointField→+*R) (g : R) :
    (archiveRawReducedDeck g (559:R) (1:R) 4).x=eval centerOneMiddleX4Residue g := by
  have h : (archiveRawReducedDeck g (559:R) (1:R) 4).x=Packing.read g x4Expr :=
    actual_center_one_paid_middle_x4_with_z_read f g (.atom centerOneMiddleZ4Residue)
      (actual_center_one_middle_z4_residue f g)
  exact h.trans (center_one_middle_read_of_prime_carry f g x4Expr centerOneMiddleX4Residue x4Carry x4_check)

end {ns}
"""

FRONT = """module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1MiddleNumeratorRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1MiddleZ3Residue
{himport}
@[expose] public section

/-! One actual front middle numerator after the checked denominator
read. Its only possible complement term is the top degree slot. -/
namespace {ns}
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing
{hopens}
def centerOneMiddleX3Residue : ZP := {r}
private def x3Carry : ZP := {k}
private def x3Expr : Expr := centerOnePaidMiddleX3WithZ (.atom centerOneMiddleZ3Residue)

private theorem x3_check :
    equalCheck {radix} x3Expr
      {rhs}=true := by
  decide

theorem actual_center_one_middle_x3_residue {{R : Type*}} [CommRing R]
    (f : PointField→+*R) (g : R){root} :
    (archiveRawReducedDeck g (559:R) (1:R) 3).x=eval centerOneMiddleX3Residue g := by
  have h : (archiveRawReducedDeck g (559:R) (1:R) 3).x=Packing.read g x3Expr :=
    actual_center_one_paid_middle_x3_with_z_read f g (.atom centerOneMiddleZ3Residue)
      (actual_center_one_middle_z3_residue f g)
{finish}
end {ns}
"""


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def table(files, key, name, size, slot=None):
    text = files[PF + key + ".lean"]
    fields = re.findall(rf"^def {name} : [^\n]+? :=\s*!?(\[[^\n]*\])$", text, re.M)
    need(len(fields) == 1, "not one ascending literal: " + name)
    field = fields[0]
    if slot is not None:
        rows = re.findall(r"\[[^\[\]\n]*\]", field)
        need(slot < len(rows), "missing table slot")
        field = rows[slot]
    v = ast.literal_eval(field)
    need(isinstance(v, list) and len(v) == size, "literal length mismatch: " + name)
    need(all(type(n) is int and 0 <= n < P for n in v), "noncanonical coefficient: " + name)
    return v


def norm(v):
    return sum(map(abs, v))


def trim(v):
    while len(v) > 1 and v[-1] == 0:
        v.pop()
    return v


def point(v, x):
    h = 0
    for a in reversed(v):
        h = (h * x + a) % P
    return h


def packed(v, radix, cap, lim):
    need(len(v) <= cap, "packed polynomial exceeds slot cap")
    h = 0
    for a in reversed(v):
        h = lim(h * radix + a)
    return h


def signed_digits(z, radix, cap):
    v = []
    while z and len(v) < cap:
        z, a = divmod(z, radix)
        need(a != radix // 2, "ambiguous signed digit")
        if a > radix // 2:
            z += 1
            a -= radix
        v.append(a)
    need(z == 0, "carry exceeds slot cap")
    return v


def cert(terms, scalar, cap, pow2, bits, get_modulus=None):
    """Each term is a scalar times X^shift times a product of two short inputs."""
    radix = 1 << pow2
    raw = [0] * cap

    def lim(n):
        need(abs(n).bit_length() <= bits, "integer exceeds bit cap")
        return n

    expr = weight = 0
    for a, shift, u, v in terms:
        need(len(u) + len(v) - 1 + shift <= cap, "source degree exceeds cap")
        for i, x in enumerate(u):
            for j, y in enumerate(v):
                k = shift + i + j
                raw[k] = (raw[k] + a * x * y) % P
        ul = packed(u, radix, cap, lim)
        vl = packed(v, radix, cap, lim)
        expr = lim(expr + lim(lim(lim(a * ul) * vl) * radix ** shift))
        weight += abs(a) * norm(u) * norm(v)
    q, mod = 0, []
    if get_modulus is not None:
        need(cap == 34, "only this monic-degree reduction is authorized")
        q = raw[33]
        if q:
            mod = get_modulus()
            need(len(mod) == 34 and mod[-1] == 1, "wrong monic complement")
            raw = [(raw[i] - q * mod[i]) % P for i in range(33)]
    residue = trim(raw)
    for x in range(cap):
        rhs = (point(residue, x) + q * point(mod, x)) % P
        need(rhs == scalar(x) % P, "independent point comparison failed")
    rv = packed(residue, radix, cap, lim)
    qv = lim(q * packed(mod, radix, cap, lim))
    w, extra = divmod(lim(expr - rv - qv), P)
    need(extra == 0, "nonintegral packed carry")
    carry = signed_digits(w, radix, cap)
    need(expr == lim(lim(rv + qv) + lim(P * packed(carry, radix, cap, lim))),
         "exact packed identity failed")
    total = weight + norm(residue) + q * norm(mod) + P * norm(carry)
    need(total < radix, "strict L1 bound failed")
    return {
        "residue": residue, "quotient": [q] if q else [], "carry": carry,
        "tested_points": cap, "slot_cap": cap, "radix": radix, "bit_cap": bits,
        "packed_bit_lengths": [abs(v).bit_length() for v in (expr, rv, qv, w)],
        "weight": weight, "strict_total_weight": total, "used_h1": bool(q),
    }


def rear(files):
    r0 = table(files, "RawR0Residue", "centerOneR0Residue", 23)
    r1 = table(files, "RawR1Residue", "centerOneR1Residue", 23)
    a2 = table(files, "Column2Residue", "centerOneColumn2Residues", 9, 0)
    b2 = table(files, "Column2Residue", "centerOneColumn2Residues", 8, 1)
    a3 = table(files, "Column3AResidue", "centerOneC3AResidue", 9)
    b3 = table(files, "Column3TailResidue", "centerOneColumn3TailResidues", 8, 0)

    def zp(x):
        return -point(r0, x) * point(a2, x) - point(r1, x) * point(a3, x)

    def xp(x):
        return (1 - 4 * x) * zp(x) + x * x * (point(r0, x) * point(b2, x) + point(r1, x) * point(b3, x))

    z = cert([(-1, 0, r0, a2), (-1, 0, r1, a3)], zp, 31, 36, 1280)
    x = cert([(1, 0, [1, -4], z["residue"]), (1, 2, r0, b2), (1, 2, r1, b3)], xp, 32, 36, 1280)
    return PF + "MiddleZ4X4Residue.lean", REAR.format(
        ns=NS, radix=z["radix"], zr=z["residue"], zk=z["carry"], xr=x["residue"], xk=x["carry"]
    ), {"z4": z, "x4": x}


def front(files):
    r0 = table(files, "RawR0Residue", "centerOneR0Residue", 23)
    r2 = table(files, "RawR2Residue", "centerOneR2Residue", 25)
    z3 = table(files, "MiddleZ3Residue", "centerOneMiddleZ3Residue", 33)
    a0 = table(files, "Column0Residue", "centerOneColumn0Residues", 11, 0)
    b1 = table(files, "Column1Residue", "centerOneColumn1Residues", 10, 1)
    a2 = table(files, "Column2Residue", "centerOneColumn2Residues", 9, 0)
    b3 = table(files, "Column3TailResidue", "centerOneColumn3TailResidues", 8, 0)
    need("def rearGuard (v : R) := v^3*(v-1)^2*(v-2)" in
         files["SDIRK8CleanOpeningArchiveQ0Factor.lean"], "stock guard mismatch")
    guard = 559 ** 3 * 558 ** 2 * 557 % P

    def xp(x):
        r0v, r2v = point(r0, x), point(r2, x)
        gmod = pow(559, 3, P) * pow(558, 2, P) * 557 % P
        return (-554 * x * point(z3, x) - x * x * (r0v * point(b1, x) + r2v * point(b3, x))
                + gmod * x * (r0v * point(a0, x) + r2v * point(a2, x)))

    x = cert([(-554, 1, z3, [1]), (-1, 2, r0, b1), (-1, 2, r2, b3),
              (guard, 1, r0, a0), (guard, 1, r2, a2)], xp, 34, 42, 1536,
             lambda: table(files, "H1Factor", "monicComplement", 34))
    if x["used_h1"]:
        himport = "public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1H1Factor\n"
        hopens = "open VerticalCenter1Record (monicComplement)\n" \
                 "open VerticalCenter2Coefficients (prime_int_zero)\n"
        rhs = ("(.plus (.atom centerOneMiddleX3Residue)\n"
               f"        (.plus (.times (.atom monicComplement) (.atom {x['quotient']}))\n"
               "          (.coeff 1031 (.atom x3Carry))))")
        extra = " (root : eval monicComplement g=0)"
        finish = ("  have read : Packing.read g x3Expr=eval centerOneMiddleX3Residue g := by\n"
                  "    simpa only [Packing.read,root,prime_int_zero f,zero_mul,add_zero] using eq_of_packed g x3_check\n"
                  "  exact h.trans read\n")
    else:
        himport = hopens = extra = ""
        rhs = "(.plus (.atom centerOneMiddleX3Residue) (.coeff 1031 (.atom x3Carry)))"
        finish = ("  exact h.trans (center_one_middle_read_of_prime_carry f g x3Expr\n"
                  "    centerOneMiddleX3Residue x3Carry x3_check)\n")
    return PF + "MiddleX3Residue.lean", FRONT.format(
        ns=NS, himport=himport, hopens=hopens, r=x["residue"], k=x["carry"], radix=x["radix"],
        rhs=rhs, root=extra, finish=finish
    ), {"x3": x}


def main():
    need(len(sys.argv) == 4 and sys.argv[1] in ("rear4", "front3"),
         "usage: generate-center-one-middle.py (rear4|front3) ROOT ABSENT_OUTPUT")
    selector = sys.argv[1]
    root = Path(sys.argv[2]).resolve(strict=True)
    raw = Path(sys.argv[3])
    need(raw.is_absolute() and raw.name not in ("", ".", ".."), "output must be absolute")
    out = raw.parent.resolve(strict=True) / raw.name
    need(root != out and root not in out.parents, "output is inside source checkout")
    need(not out.exists() and not out.is_symlink(), "output must be absent")
    pins = {**BASE_PINS, **(REAR_PINS if selector == "rear4" else FRONT_PINS)}
    need(len(pins) == (11 if selector == "rear4" else 15), "wrong input-scope count")
    files = {}
    for name, digest in pins.items():
        b = (root / SRC / name).read_bytes()
        need(sha(b) == digest, "input pin mismatch: " + name)
        files[name] = b.decode("utf-8")

    leaf, source, receipts = (rear(files) if selector == "rear4" else front(files))
    lean = source.encode("utf-8")
    order = f"{sha(lean)}  {leaf}\n".encode("utf-8")
    receipt = {
        "selector": selector, "source_pins": pins, "leaf": leaf, "lean_sha256": sha(lean),
        "order_sha256": sha(order), "coordinates": receipts,
    }
    payload = (json.dumps(receipt, indent=2, sort_keys=True) + "\n").encode("utf-8")
    out.mkdir(exist_ok=False)
    (out / leaf).write_bytes(lean)
    (out / "LEAN-ORDER.sha256").write_bytes(order)
    (out / "receipt.json").write_bytes(payload)
    print(json.dumps({"selector": selector, "lean_sha256": sha(lean), "order_sha256": sha(order),
                      "receipt_sha256": sha(payload),
                      "coordinates": {k: {"slots": len(v["residue"]), "carry_slots": len(v["carry"]),
                                          "quotient_slots": len(v["quotient"])}
                                      for k, v in receipts.items()}}, sort_keys=True))


if __name__ == "__main__":
    main()
