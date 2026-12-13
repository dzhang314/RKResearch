#!/usr/bin/env python3
"""Only the three remaining sample-zero signs, through original q16."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

D = "ai-generated/lean/RKCert/ReviewedNative/"
T = "SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClock"
Q16 = D + T + "PackedQ16One.lean"
SEED = D + T + "PackedSeedOneData.lean"
Q18 = D + T + "PackedQ18Pilot.lean"
ROOT2 = D + T + "PackedRootTwo.lean"
ROOT3 = D + T + "PackedRootThree.lean"
TRACE = D + T + "PackedTrace.lean"
AR = "ai-generated/research/sdirk8-double-clock-packed-"
QR16 = AR + "q16-plus-plus/receipt.json"
QR17 = AR + "seed-plus-plus/receipt.json"
QR18 = AR + "q18/receipt.json"
QRROOT = AR + "roots/receipt.json"
PINS = {
    Q16: "492e3fc606bda7fb2db42f1949fe4202515e046a9636787965b2cf06737716ca",
    SEED: "857c6083e40debf3870386d150b92439e56de7735777e4d850927a5ed486b6cc",
    Q18: "e585afefb7c70d7d1440fe1ee251523cf678726363b9e76c6df5a6fa443d01f8",
    ROOT2: "f26da1f9e7bd487d5aabbcad5cf388e12f68d934c4f735f7e488279a9860d1d6",
    ROOT3: "82ef7f88b79db94937932082a3e34b93672bba83d2d9e40c22947e8a7582ff35",
    TRACE: "e7e5198a90805bf1f410e4538e4e43aaf8c2ded2af00c6f20a6a4c42826d3c0f",
    D + T + "PackedSeedOneAtoms.lean": "eab0ab6cc4a37c2ec858c8f95bfc7b4a9a03c426b80f7a86f3e35abd10e06a80",
    D + T + "PackedSeedFit.lean": "836e518e8c5d36b46c4307e26875b4e3717992d3953df3e3a4abf3f08d054bf8",
    D + T + "PackedRowCertificate.lean": "49aa332ccc0aacb77fe608a1788de2aaa80e289fafbaa1ba37d99efc5593ca22",
    D + T + "ZeroImageRead.lean": "1f0e8b2e7b8b0e5061ad9f6cbc0e17f6a1ec5c88814236e98bfeb519bb8913e5",
    D + T + "ZeroImageSeed.lean": "eceb45d5669f0392935b96e6fe284cf8950a1b1a49c39fc2a0b0dde732aeff8f",
    QR16: "54c642794da9dd92ac4c9ca8cd34871532e60a38e6a978bc6fe7ef811e212089",
    QR17: "49f18b4310fd8619c8bd2168e4f89111922b92b1b3ae5d555675d56680f4ea60",
    QR18: "4d1862ff9c5f0e66c8c4301e360b66a8c21f78b947014955cead371a6e3926a7",
    QRROOT: "e941a4b893bf1917f18f5ecaccdfe9ae3ed8baf603f5d62cf786bd7586fc2c44",
}
PRODUCT_CAP = 68
REMAINDER_CAP = 45
BITS_CAP = 3065
PRODUCTS = REMAINDERS = BITS = 0


def fail(gate):
    raise SystemExit(gate)


def watch(stage, x):
    global BITS
    k = x.bit_length()
    if k > BITS_CAP:
        fail(stage + ": register bound")
    BITS = max(BITS, k)
    return x


def m(stage, x, y):
    global PRODUCTS
    if PRODUCTS >= PRODUCT_CAP:
        fail(stage + ": product cap")
    PRODUCTS += 1
    return watch(stage, x * y)


def r(stage, x, M):
    global REMAINDERS
    if REMAINDERS >= REMAINDER_CAP:
        fail(stage + ": remainder cap")
    REMAINDERS += 1
    return watch(stage, x % M)


def source_pins():
    result = {}
    for file, expected in PINS.items():
        with Path(file).open("rb") as f:
            raw = f.read(65537)
        if len(raw) > 65536 or sha256(raw).hexdigest() != expected:
            fail(file + ": exact source pin")
        result[file] = raw
    return result


def named_literal(line, name):
    s = rb"(?m)^def " + re.escape(name) + rb" : \xe2\x84\xa4 :=[ \n]+(0x(?:0|[1-9a-f][0-9a-f]{0,389}))$"
    v = re.findall(s, line)
    if len(v) != 1:
        fail(name.decode() + ": literal name or boundary")
    return v[0].decode("ascii")


def candidate_ingress(bank):
    root = json.loads(bank[QRROOT])
    seed = json.loads(bank[QR17])
    q18 = json.loads(bank[QR18])
    q16 = json.loads(bank[QR16])
    a = named_literal(bank[ROOT2], b"quadraticDoublePackedRootTwoInt")
    b = named_literal(bank[ROOT3], b"quadraticDoublePackedRootThreeInt")
    if (root["schema"] != "sdirk8-double-clock-packed-roots-v1"
            or root["modulus"] != "(23^52)^6"
            or [(v["radicand"], v["root_hex"]) for v in root["candidates"]] != [(2, a), (3, b)]):
        fail("accepted roots do not match exact receipt")
    p = named_literal(bank[SEED], b"quadraticDoublePackedSeedOneP")
    q = named_literal(bank[SEED], b"quadraticDoublePackedSeedOneQ")
    if (seed["schema"] != "sdirk8-double-clock-packed-seed-plus-plus-v1" or seed["signs"] != [1, 1]
            or seed["coordinates"] != [[17, 0], [17, 1]]
            or (p, q, seed["q17_first_carry"], seed["q17_second_carry"])
            != (seed["q17_first_hex"], seed["q17_second_hex"], -1, 0)):
        fail("paid q17 atoms do not match exact receipt")
    t = named_literal(bank[Q18], b"quadraticDoublePackedQ18Pilot")
    if q18["coordinate"] != [18, 0] or q18["candidate_hex"] != t:
        fail("paid q18 atom does not match exact receipt")
    if (q16["schema"] != "sdirk8-double-clock-packed-q16-plus-plus-v1" or q16["signs"] != [1, 1]
            or q16["coordinates"] != [[16, 0], [16, 1], [16, 2]] or q16["fuel"] != [2, 1, 0]
            or len(q16["cells"]) != 3 or not q16["cells"][2]["out_is_atom"]):
        fail("paid q16 receipt shape or fuel")
    c, d, e = q16["cells"]
    if [v["carry"] for v in (c, d, e)] != [-1, 0, -1]:
        fail("paid q16 carry ledger")
    text = (
        "def quadraticDoublePackedQ16OneCells : List QuadraticDoublePackedRowCell :=\n"
        f"  let c : ℤ := {e['atom_hex']}\n"
        f"  [⟨{c['atom_hex']},{c['carry']},{c['out_hex']}⟩,\n"
        f"   ⟨{d['atom_hex']},{d['carry']},{d['out_hex']}⟩,\n"
        f"   ⟨c,{e['carry']},c⟩]\n"
    )
    if bank[Q16].count(text.encode("utf-8")) != 1:
        fail("paid q16 cell literals do not match exact receipt")
    return tuple(int(h, 16) for h in (a, b, p, q, t, c["atom_hex"], d["atom_hex"], e["atom_hex"]))


def radix(bank):
    if bank[TRACE].count(b"def quadraticDoublePackedRadix : \xe2\x84\x95 := 23^52") != 1:
        fail("pinned radix anchor")
    if bank[TRACE].count(b"def quadraticDoublePackedModulus : \xe2\x84\x95 := quadraticDoublePackedRadix^6") != 1:
        fail("pinned modulus anchor")
    k, x, B = 52, 23, 1
    while k:
        if k & 1:
            B = m("radix product", B, x)
        k >>= 1
        if k:
            x = m("radix square", x, x)
    if PRODUCTS != 8 or not (1 << 233) < B < (1 << 236):
        fail("radix product count or range")
    B2 = m("modulus square", B, B)
    B3 = m("modulus cube", B2, B)
    M = m("modulus sixth", B3, B3)
    if PRODUCTS != 11 or not 27 < B < M < (1 << 1412):
        fail("modulus product count or range")
    return B, M


def weights(a, b, B, M):
    u = watch("signed opening offset", 1 + a)
    t = m("factorized slope-time", B, 27 + m("factorized slope", 15, b))
    l = watch("factorized opposite clock", 3 + b + t)
    xr = watch("factorized x", l + u + u)
    yr = m("factorized y", u, l)
    s = watch("expanded slope-time",
              m("expanded constant-time", 27, B) + m("expanded b-slope", 15, m("expanded b-time", b, B)))
    xu = watch("expanded x", 5 + a + a + b + s)
    yu = watch("expanded y", 3 + b + m("expanded y constant cross", a, 3 + b)
               + s + m("expanded y slope cross", a, s))
    if (xr, yr) != (xu, yu):
        fail("factorized and expanded weights differ")
    x, y = r("x factor residue", xr, M), r("y factor residue", yr, M)
    if (x, y) != (r("x expanded residue", xu, M), r("y expanded residue", yu, M)):
        fail("both routes' weight residues differ")
    return x, y


def seed(p, q, t, x, y, M):
    h = r("seed residue", watch("raw seed", p + p + m("seed middle", x, q) + m("seed rear", y, t)), M)
    h2 = r("independent combined seed",
           watch("independent termwise seed",
                 r("seed p term", p + p, M) + r("seed q term", m("termwise seed q product", q, x), M)
                 + r("seed q18 term", m("termwise seed q18 product", t, y), M)), M)
    if h != h2:
        fail("whole-seed and term-by-term seed checks differ")
    return h


def q16_tail(c, d, e, x, y, h, M):
    z1 = r("inner q16 fuel one", watch("raw q16 fuel one", d + d + m("inner q16 last atom", x, e)), M)
    z0 = r("inner q16 fuel two", watch("raw q16 fuel two", c + c + c + c
                                       + m("inner q16 next carry", x, z1)), M)
    t = r("q16 outer step", watch("q16 raw outer", z0 + m("outer carried q17 seed", y, h)), M)
    x2 = r("expanded row square", m("expanded row square product", x, x), M)
    xd = m("expanded q16 middle", x, d)
    row = watch("expanded q16 row", c + c + c + c + xd + xd + m("expanded q16 last atom", x2, e))
    z0_other = r("expanded q16 row residue", row, M)
    t_other = r("expanded q16 outer step", watch("expanded q16 raw outer",
                                                row + m("expanded carried q17 seed", h, y)), M)
    if (z0, t) != (z0_other, t_other):
        fail("nested and expanded q16 row/outer disagree")
    return z0, z1, t


def main():
    if sys.argv[1:] != ["three-other-q16-tails-only"]:
        fail("only selector: three-other-q16-tails-only")
    bank = source_pins()
    a, b, p, q, t, c, d, e = candidate_ingress(bank)
    B, M = radix(bank)
    if not (0 < a < M and 0 < b < M and all(0 <= i < M for i in (p, q, t, c, d, e))):
        fail("paid operand canonical range")
    result = []
    for va, vb in ((1, -1), (-1, 1), (-1, -1)):
        start = PRODUCTS, REMAINDERS
        x, y = weights(a if va == 1 else -a, b if vb == 1 else -b, B, M)
        h = seed(p, q, t, x, y, M)
        row, mid, out = q16_tail(c, d, e, x, y, h, M)
        if (PRODUCTS - start[0], REMAINDERS - start[1]) != (19, 15):
            fail("individual sign operation count")
        result.append({"signs": [va, vb], "x_hex": hex(x), "y_hex": hex(y), "h17_hex": hex(h),
                       "row16_hex": hex(row), "mid16_hex": hex(mid), "h16_hex": hex(out)})
    if (PRODUCTS, REMAINDERS) != (PRODUCT_CAP, REMAINDER_CAP):
        fail("total operation count")
    print(json.dumps({
        "schema": "sdirk8-double-clock-packed-q16-three-signs-v1",
        "input_pins": PINS,
        "reused_original_atoms": [[17, 0], [17, 1], [18, 0], [16, 0], [16, 1], [16, 2]],
        "original_atom_evaluations": 0,
        "time_width": 6,
        "last_band": 16,
        "all_two_route_checks_passed": True,
        "products": PRODUCTS,
        "remainders": REMAINDERS,
        "maximum_register_bits": BITS,
        "signed_results": result,
    }, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
