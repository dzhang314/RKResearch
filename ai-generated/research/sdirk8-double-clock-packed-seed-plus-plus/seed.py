#!/usr/bin/env python3
"""One exact (+,+) q17/q18 seed; no q16, prefix, or additional sign."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

DIR = "ai-generated/lean/RKCert/ReviewedNative/"
STEM = "SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClock"
P17 = DIR + "SDIRK8ValuationClockP17.lean"
STAGES = DIR + STEM + "LiteralStages.lean"
TRACE = DIR + STEM + "PackedTrace.lean"
WEIGHTS = DIR + STEM + "ZeroImageRead.lean"
ROOT_TWO = DIR + STEM + "PackedRootTwo.lean"
ROOT_THREE = DIR + STEM + "PackedRootThree.lean"
Q18 = DIR + STEM + "PackedQ18Pilot.lean"
ROOT_RECEIPT = "ai-generated/research/sdirk8-double-clock-packed-roots/receipt.json"
Q18_RECEIPT = "ai-generated/research/sdirk8-double-clock-packed-q18/receipt.json"
PINS = {
    P17: "3d421460eeb45f4586a8dc2693aaf1a169b19a80b0c37d3c5a58ca22432da343",
    STAGES: "9296239ee51ca00eb4678a9997bf94c7c6ea981c5ca73dc88cc73ce1490dd29d",
    TRACE: "e7e5198a90805bf1f410e4538e4e43aaf8c2ded2af00c6f20a6a4c42826d3c0f",
    WEIGHTS: "1f0e8b2e7b8b0e5061ad9f6cbc0e17f6a1ec5c88814236e98bfeb519bb8913e5",
    DIR + STEM + "ZeroImageSeed.lean": "eceb45d5669f0392935b96e6fe284cf8950a1b1a49c39fc2a0b0dde732aeff8f",
    DIR + STEM + "PackedBlock.lean": "5aaace7faa6145b198884ebd5dc659548567361b8e75221a5e41e212fcf9df36",
    DIR + STEM + "PackedSeedFit.lean": "836e518e8c5d36b46c4307e26875b4e3717992d3953df3e3a4abf3f08d054bf8",
    ROOT_TWO: "f26da1f9e7bd487d5aabbcad5cf388e12f68d934c4f735f7e488279a9860d1d6",
    ROOT_THREE: "82ef7f88b79db94937932082a3e34b93672bba83d2d9e40c22947e8a7582ff35",
    Q18: "e585afefb7c70d7d1440fe1ee251523cf678726363b9e76c6df5a6fa443d01f8",
    DIR + "IntegerPolyRootReplay.lean": "d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
    ROOT_RECEIPT: "e941a4b893bf1917f18f5ecaccdfe9ae3ed8baf603f5d62cf786bd7586fc2c44",
    Q18_RECEIPT: "4d1862ff9c5f0e66c8c4301e360b66a8c21f78b947014955cead371a6e3926a7",
}
PRODUCT_CAP = 48
REMAINDER_CAP = 11
BITS_CAP = 3065
PRODUCTS = REMAINDERS = BITS = 0


def fail(stage):
    raise SystemExit(stage)


def watch(stage, v):
    global BITS
    n = v.bit_length()
    if n > BITS_CAP:
        fail(stage + ": integer register threshold")
    BITS = max(BITS, n)
    return v


def mul(stage, a, b):
    global PRODUCTS
    if PRODUCTS >= PRODUCT_CAP:
        fail(stage + ": product threshold")
    PRODUCTS += 1
    return watch(stage, a * b)


def mod(stage, a, M):
    global REMAINDERS
    if REMAINDERS >= REMAINDER_CAP:
        fail(stage + ": remainder threshold")
    REMAINDERS += 1
    return watch(stage, a % M)


def read_pins():
    out = {}
    for path, digest in PINS.items():
        with Path(path).open("rb") as f:
            raw = f.read(65537)
        if len(raw) > 65536 or sha256(raw).hexdigest() != digest:
            fail(path + ": source size/hash gate")
        out[path] = raw
    return out


def named_hex(raw, name):
    rx = rb"(?m)^def " + re.escape(name) + rb" : \xe2\x84\xa4 :=[ \n]+(0x[1-9a-f][0-9a-f]{0,389})$"
    found = re.findall(rx, raw)
    if len(found) != 1:
        fail(name.decode() + ": literal boundary")
    return found[0].decode("ascii")


def original_atoms(bank):
    for word, i in [(b"First", b"0"), (b"Second", b"1")]:
        s = b"def quadraticDoubleHigh17" + word + b" : ZP := SymmetricSource.q17.getD " + i + b" []"
        if bank[STAGES].count(s) != 1:
            fail("q17 alias gate")
    raw = bank[P17]
    anchor = b"def q17 : List ZP:=\n  [["
    if raw.count(anchor) != 1:
        fail("q17 original rows entry gate")
    body = raw.partition(anchor)[2]
    stop = b"],\n  ["
    if body.count(stop) != 1:
        fail("two q17 source atoms gate")
    left, right = body.split(stop, 1)
    atoms, token_hashes = [], []
    for p in (left, right):
        m = re.match(rb"((?:(?:0|-?[1-9][0-9]{0,23}),){6})", p[:192])
        if m is None:
            fail("six original signed q17 coefficients gate")
        tokens = m.group(1)
        slots = tuple(int(t) for t in tokens[:-1].split(b","))
        if len(slots) != 6 or any(abs(s) > (1 << 77) for s in slots):
            fail("six original signed q17 bounds")
        atoms.append(slots)
        token_hashes.append(sha256(tokens).hexdigest())
    return atoms, token_hashes


def named_operands(bank):
    a = named_hex(bank[ROOT_TWO], b"quadraticDoublePackedRootTwoInt")
    b = named_hex(bank[ROOT_THREE], b"quadraticDoublePackedRootThreeInt")
    r = named_hex(bank[Q18], b"quadraticDoublePackedQ18Pilot")
    lifts = json.loads(bank[ROOT_RECEIPT])
    roots = lifts["candidates"]
    if (lifts["schema"] != "sdirk8-double-clock-packed-roots-v1"
            or lifts["modulus"] != "(23^52)^6"
            or [(t["radicand"], t["root_hex"]) for t in roots] != [(2, a), (3, b)]):
        fail("root module literals do not match the paid finite lift receipt")
    p18 = json.loads(bank[Q18_RECEIPT])
    if p18["coordinate"] != [18, 0] or p18["candidate_hex"] != r:
        fail("paid q18 module literal and receipt mismatch")
    return (int(a, 16), int(b, 16), int(r, 16))


def radix():
    count, b, B = 52, 23, 1
    while count:
        if count & 1:
            B = mul("radix multiplication", B, b)
        count >>= 1
        if count:
            b = mul("radix square", b, b)
    if PRODUCTS != 8 or not (1 << 233) < B < (1 << 236):
        fail("radix ladder size/count gate")
    B2 = mul("modulus ladder square", B, B)
    B3 = mul("modulus ladder cube", B2, B)
    M = mul("modulus ladder sixth", B3, B3)
    if not 27 < B < M < (1 << 1412):
        fail("modulus ladder size gate")
    powers = [1, B]
    for i in range(2, 7):
        powers.append(mul("independent positional ladder", B, powers[-1]))
    if powers[6] != M:
        fail("positional and modulus ladders disagree")
    return B, M, powers


def atom(d, powers, B, M):
    h = d[-1]
    for s in reversed(d[:-1]):
        h = watch("Horner input accumulation", mul("Horner input product", h, B) + s)
    pos = d[0]
    for j in range(1, 6):
        pos = watch("positional input accumulation", pos + mul("positional input product", d[j], powers[j]))
    if h != pos or not -M < h < M:
        fail("actual q17 atom exact signed Horner/positional equality or carry range")
    c = -1 if h < 0 else 0
    residue = watch("canonical signed atom", h + M if c == -1 else h)
    if residue != mod("independent original atom residue", pos, M) or not 0 <= residue < M:
        fail("q17 canonical carry check")
    return residue, c


def weights(a, b, B, M):
    u = watch("affine opening", 1 + a)
    t = mul("factorized slope-time", B, 27 + mul("factorized slope", 15, b))
    l = watch("factorized opposite clock", 3 + b + t)
    xp = watch("factorized x weight", l + u + u)
    yp = mul("factorized y weight", u, l)
    tb = watch("independent expanded slope-time",
               mul("expanded fixed slope-time", 27, B) +
               mul("expanded diagonal slope-time", 15, mul("expanded diagonal-time", b, B)))
    xq = watch("expanded x weight", 5 + a + a + b + tb)
    yq = watch("expanded y weight", 3 + b + mul("expanded constant cross", a, 3 + b)
               + tb + mul("expanded slope cross", a, tb))
    if xp != xq or yp != yq:
        fail("factorized and expanded affine weights disagree")
    x = mod("factorized x residue", xp, M)
    y = mod("factorized y residue", yp, M)
    if x != mod("expanded x residue", xq, M) or y != mod("expanded y residue", yq, M):
        fail("two route affine-weight residues disagree")
    return x, y


def seed(p, q, r, x, y, M):
    raw = watch("signed 2p+xq+yr", p + p + mul("seed q contribution", x, q) + mul("seed q18 contribution", y, r))
    r1 = mod("left-to-right seed residue", raw, M)
    separate = watch("independently reduced disjoint terms",
                     mod("twice p reduced separately", p + p, M) +
                     mod("q term reduced separately", mul("separate q contribution", q, x), M) +
                     mod("q18 term reduced separately", mul("separate q18 contribution", r, y), M))
    r2 = mod("termwise seed residue", separate, M)
    if r1 != r2:
        fail("single versus termwise seed residues disagree")
    return r1


def main():
    if sys.argv[1:] != ["seed-plus-plus-only"]:
        fail("only selector: seed-plus-plus-only")
    src = read_pins()
    if src[TRACE].count(b"def quadraticDoublePackedRadix : \xe2\x84\x95 := 23^52") != 1:
        fail("original radix anchor")
    if src[TRACE].count(b"def quadraticDoublePackedModulus : \xe2\x84\x95 := quadraticDoublePackedRadix^6") != 1:
        fail("original modulus anchor")
    (f, s), token_hashes = original_atoms(src)
    a, b, r18 = named_operands(src)
    B, M, powers = radix()
    if not (0 < a < M and 0 < b < M and 0 <= r18 < M):
        fail("checked positive-root / q18 canonical operand range")
    p, pcarry = atom(f, powers, B, M)
    q, qcarry = atom(s, powers, B, M)
    x, y = weights(a, b, B, M)
    r = seed(p, q, r18, x, y, M)
    if (PRODUCTS, REMAINDERS) != (PRODUCT_CAP, REMAINDER_CAP):
        fail("final exact operation ledger")
    print(json.dumps({
        "schema": "sdirk8-double-clock-packed-seed-plus-plus-v1",
        "input_pins": PINS,
        "coordinates": [[17, 0], [17, 1]],
        "signs": [1, 1],
        "time_width": 6,
        "source_tokens_sha256": token_hashes,
        "all_two_route_checks_passed": True,
        "products": PRODUCTS,
        "remainders": REMAINDERS,
        "maximum_register_bits": BITS,
        "q17_first_hex": hex(p),
        "q17_first_carry": pcarry,
        "q17_second_hex": hex(q),
        "q17_second_carry": qcarry,
        "x_hex": hex(x),
        "y_hex": hex(y),
        "seed_hex": hex(r),
    }, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
