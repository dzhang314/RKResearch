#!/usr/bin/env python3
"""Only the actual center-one S0=Z3*Z4 polynomial mod original h1."""
import ast
import hashlib
import json
import re
import sys
from pathlib import Path

P, B = 1031, 1 << 36
N, HDEG, BITS = 62, 33, 2304
WIDTH = 6
PF = "SDIRK8CleanOpeningArchiveVerticalCenter1"
SRC = Path("ai-generated/lean/RKCert/ReviewedNative")
LEAF = PF + "ZProdSuffix.lean"
PINS = {
    PF + "MiddleZ3Residue.lean": "8e7126af3d597ac48f239d1847c43339e778558c42e2054a8205c83cea0dbd3e",
    PF + "MiddleZ4X4Residue.lean": "719ec46dacbe1b39ec6ed74a85d7cbfd6b0cdf8323233cbfd8fdca7cf78032aa",
    PF + "PaidSuffixRead.lean": "0cbbbae5cce9788aa4d4e24d2a3c1324d3d298fde733e785bcdc3459167ba10d",
    PF + "H1Factor.lean": "083e434d6ba347342e10a2dcad15277db404554a7d2af915b91f3a9821a27d11",
    "SDIRK8CleanOpeningArchiveVerticalCenter2SuffixPilot.lean":
        "acc1adde9af08c7a39d22b8b6fe58b738c46940bc09487ae8c13e1e0c0dbc8fb",
    "IntegerChunkedBezout.lean": "8eba42b642704d515f6b86ce680dc8be232e40482f97e7e6e63bc62f27293b8f",
    "IntegerPackedExprEquality.lean": "6e535e8654cdabea58bce606862db5b9eb944a9d2fcf93b5a6f99393d52212ed",
}

SOURCE = """module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1PaidSuffixRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2SuffixPilot

@[expose] public section

/-! Only the actual center-one product of the two middle denominators
is reduced, at a root of the unchanged monic complement. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open NormalizedTable IntegerPolyRootReplay
open VerticalCenter1Record (monicComplement)
open VerticalCenter2Coefficients (checkedModBlocks read_mod_blocks prime_int_zero)

private def hBlocks : List ZP :=
  [monicComplement.take 6,(monicComplement.drop 6).take 6,(monicComplement.drop 12).take 6,
    (monicComplement.drop 18).take 6,(monicComplement.drop 24).take 6,(monicComplement.drop 30).take 6]

private theorem h_blocks_exact : hBlocks.flatten=monicComplement := by
  decide

def centerOneSuffixS0ResidueBlocks : List ZP := {rb}
def centerOneSuffixS0Residue : ZP := centerOneSuffixS0ResidueBlocks.flatten
private def quotient : List ZP := {qb}
private def carry : List ZP := {kb}

private theorem s0_check :
    checkedModBlocks {radix} 1031 (centerOnePaidSuffixProducts 0)
      hBlocks centerOneSuffixS0ResidueBlocks quotient carry=true := by
  decide

theorem actual_center_one_z_product_suffix_residue {{R : Type*}} [CommRing R]
    (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    let p:=archiveRawReducedDeck g (559:R) (1:R)
    (p 3).z*(p 4).z=eval centerOneSuffixS0Residue g := by
  have root' : eval hBlocks.flatten g=0 := by rw [h_blocks_exact,root]
  exact (actual_center_one_paid_suffix_z_product f g).trans
    (read_mod_blocks g root' (prime_int_zero f) s0_check)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
"""


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def literal(text, name, slots):
    found = re.findall(rf"^def {name} : ZP :=\s*(\[[^\[\]\n]*\])$", text, re.M)
    need(len(found) == 1, "did not isolate exactly one literal " + name)
    arr = ast.literal_eval(found[0])
    need(type(arr) is list and len(arr) == slots, "unexpected slots " + name)
    need(all(type(a) is int and 0 <= a < P for a in arr), "noncanonical input " + name)
    return arr


def trim(v):
    while len(v) > 1 and v[-1] == 0:
        v.pop()
    return v


def product_mod_prime(a, b):
    n = len(a) + len(b) - 1
    need(n == N and n <= 65, "raw binary product cap mismatch")
    out = [0] * n
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            out[i + j] = (out[i + j] + u * v) % P
    return out


def monic_div_mod_prime(raw, h):
    need(len(h) == HDEG + 1 and h[-1] == 1, "wrong monic h1")
    w = raw[:]
    q = [0] * (len(w) - HDEG)
    for i in range(len(w) - 1, HDEG - 1, -1):
        k = i - HDEG
        q[k] = w[i]
        for j, u in enumerate(h):
            w[k + j] = (w[k + j] - q[k] * u) % P
        need(w[i] == 0, "leading coefficient not eliminated")
    need(not any(w[HDEG:]), "modular division remainder too long")
    return trim(w[:HDEG]), trim(q)


def pt(v, x):
    y = 0
    for a in reversed(v):
        y = (x * y + a) % P
    return y


def bounded(n):
    need(abs(n).bit_length() <= BITS, "packed integer exceeds bit cap")
    return n


def pack(v):
    need(len(v) <= N, "packed list exceeds 62 slots")
    n = 0
    for a in reversed(v):
        n = bounded(B * n + a)
    return n


def signed_digits(n):
    out = []
    while n and len(out) < N:
        n, d = divmod(n, B)
        need(d != B // 2, "ambiguous balanced digit")
        if d > B // 2:
            n += 1
            d -= B
        out.append(d)
    need(n == 0, "carry exceeds raw slot cap")
    return out


def blocks(v):
    return [v[i:i + WIDTH] for i in range(0, len(v), WIDTH)]


def main():
    need(len(sys.argv) == 3, "usage: generate-center-one-s0.py ROOT ABSENT_OUTPUT")
    root = Path(sys.argv[1]).resolve(strict=True)
    outarg = Path(sys.argv[2])
    need(outarg.is_absolute() and outarg.name not in ("", ".", ".."), "output must be absolute")
    out = outarg.parent.resolve(strict=True) / outarg.name
    need(root != out and root not in out.parents, "output inside checkout")
    need(not out.exists() and not out.is_symlink(), "output must be absent")
    files = {}
    for name, digest in PINS.items():
        b = (root / SRC / name).read_bytes()
        need(sha(b) == digest, "input pin mismatch " + name)
        files[name] = b.decode("utf-8")
    need("![z3 ⊠ z4," in files[PF + "PaidSuffixRead.lean"], "wrong stock suffix slot 0")

    z3 = literal(files[PF + "MiddleZ3Residue.lean"], "centerOneMiddleZ3Residue", 33)
    z4 = literal(files[PF + "MiddleZ4X4Residue.lean"], "centerOneMiddleZ4Residue", 30)
    h = literal(files[PF + "H1Factor.lean"], "monicComplement", 34)
    r, q = monic_div_mod_prime(product_mod_prime(z3, z4), h)
    need(1 <= len(r) <= 33 and 1 <= len(q) <= 29 and q[-1] != 0, "residue or quotient cap mismatch")
    for x in range(N):
        expected = pt(z3,x) * pt(z4,x) % P
        got = (pt(r,x) + pt(h,x) * pt(q,x)) % P
        need(got == expected, "independent S0 point mismatch")

    v = bounded(pack(z3) * pack(z4))
    vr = pack(r)
    vq = bounded(pack(h) * pack(q))
    signed, extra = divmod(bounded(v - vr - vq), P)
    need(extra == 0, "difference is not divisible by 1031")
    k = signed_digits(signed)
    need(v == bounded(bounded(vr + vq) + bounded(P * pack(k))), "exact packing mismatch")
    total_weight = sum(z3) * sum(z4) + sum(r) + sum(h) * sum(q) + P * sum(map(abs,k))
    need(total_weight < B, "strict L1 bound failed")
    rb, qb, kb = blocks(r), blocks(q), blocks(k)
    need(all(len(b) <= WIDTH for b in rb + qb + kb), "Horner block too long")

    lean = SOURCE.format(radix=B, rb=rb, qb=qb, kb=kb).encode("utf-8")
    order = f"{sha(lean)}  {LEAF}\n".encode("utf-8")
    rec = {
        "target": "S0 = actual middle Z3*Z4 at a root of the original monic h1",
        "source_pins": PINS, "point_count": N, "raw_slot_cap": N, "chunk_width": WIDTH,
        "input_slots": [len(z3), len(z4), len(h)], "witness_slots": [len(r), len(q), len(k)],
        "residue_blocks": rb, "quotient_blocks": qb, "carry_blocks": kb,
        "radix": B, "bit_cap": BITS, "integer_bits": [abs(a).bit_length() for a in (v,vr,vq,signed)],
        "strict_total_weight": total_weight, "lean_file": LEAF, "lean_sha256": sha(lean),
        "order_sha256": sha(order),
    }
    payload = (json.dumps(rec, sort_keys=True, indent=2) + "\n").encode("utf-8")
    out.mkdir(exist_ok=False)
    (out / LEAF).write_bytes(lean)
    (out / "LEAN-ORDER.sha256").write_bytes(order)
    (out / "receipt.json").write_bytes(payload)
    print(json.dumps({"lean_sha256": sha(lean), "order_sha256": sha(order),
                      "receipt_sha256": sha(payload), "points": N,
                      "slot_counts": [N, len(r), len(q), len(k)]}, sort_keys=True))


if __name__ == "__main__":
    main()
