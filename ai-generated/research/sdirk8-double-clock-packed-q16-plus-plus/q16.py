#!/usr/bin/env python3
"""One bounded (+,+) q16 row and its outer step over the paid seed."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

DIR = "ai-generated/lean/RKCert/ReviewedNative/"
STEM = "SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClock"
P16 = DIR + "SDIRK8ValuationClockP16.lean"
BAND = DIR + STEM + "BandSixteen.lean"
TRACE = DIR + STEM + "PackedTrace.lean"
SEED = DIR + STEM + "PackedSeedOneData.lean"
SEED_RECEIPT = "ai-generated/research/sdirk8-double-clock-packed-seed-plus-plus/receipt.json"
PINS = {
    P16: "700a1fb652fd113e878c737648aa114307b74a6f4f577bff38ecae8af67f30a3",
    BAND: "dabda97a7120e5c0702629ef8002f383a3b413c18ec31be1a0d95bf0eb0953aa",
    TRACE: "e7e5198a90805bf1f410e4538e4e43aaf8c2ded2af00c6f20a6a4c42826d3c0f",
    SEED: "857c6083e40debf3870386d150b92439e56de7735777e4d850927a5ed486b6cc",
    DIR + STEM + "PackedSeedOneWeights.lean": "141be7ad65dcf397655d0ce20753d0f433a0f878156c5d4114829efe9cbbd680",
    DIR + STEM + "PackedSeedOneChecked.lean": "6510f8a3126e2b940d3c897beff0d95b8818265158e4ab6ed46aa36d2bfe6917",
    DIR + STEM + "PackedBlock.lean": "5aaace7faa6145b198884ebd5dc659548567361b8e75221a5e41e212fcf9df36",
    DIR + STEM + "PackedSeedFit.lean": "836e518e8c5d36b46c4307e26875b4e3717992d3953df3e3a4abf3f08d054bf8",
    DIR + STEM + "ZeroImageSeed.lean": "eceb45d5669f0392935b96e6fe284cf8950a1b1a49c39fc2a0b0dde732aeff8f",
    DIR + "IntegerPolyRootReplay.lean": "d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
    SEED_RECEIPT: "49f18b4310fd8619c8bd2168e4f89111922b92b1b3ae5d555675d56680f4ea60",
}
PRODUCT_CAP = 53
REMAINDER_CAP = 9
BITS_CAP = 2827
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
            fail(path + ": size/hash gate")
        out[path] = raw
    return out


def named_hex(raw, name):
    rx = rb"(?m)^def " + re.escape(name) + rb" : \xe2\x84\xa4 :=[ \n]+(0x(?:0|[1-9a-f][0-9a-f]{0,389}))$"
    found = re.findall(rx, raw)
    if len(found) != 1:
        fail(name.decode() + ": literal boundary")
    return found[0].decode("ascii")


def original_atoms(bank):
    for word, i in [(b"First", b"0"), (b"Second", b"1"), (b"Third", b"2")]:
        s = b"def quadraticDoubleHigh16" + word + b" : ZP := SymmetricSource.q16.getD " + i + b" []"
        if bank[BAND].count(s) != 1:
            fail("q16 source alias")
    anchor = b"def q16 : List ZP:=\n  [["
    raw = bank[P16]
    if raw.count(anchor) != 1:
        fail("q16 source row entry")
    end = b"],\n  ["
    body = raw.partition(anchor)[2]
    if body.count(end) != 2:
        fail("three and only three original q16 atoms")
    atoms, hashes = [], []
    for part in body.split(end, 2):
        m = re.match(rb"((?:(?:0|-?[1-9][0-9]{0,23}),){6})", part[:192])
        if m is None:
            fail("six original q16 signed tokens")
        tokens = m.group(1)
        ds = tuple(int(s) for s in tokens[:-1].split(b","))
        if len(ds) != 6 or any(abs(d) > (1 << 77) for d in ds):
            fail("q16 signed atom bound")
        atoms.append(ds)
        hashes.append(sha256(tokens).hexdigest())
    return atoms, hashes


def seed_inputs(src):
    s = json.loads(src[SEED_RECEIPT])
    if s["schema"] != "sdirk8-double-clock-packed-seed-plus-plus-v1" or s["signs"] != [1, 1]:
        fail("only the paid positive seed is an input")
    xyz = [named_hex(src[SEED], b"quadraticDoublePackedSeedOne" + n) for n in (b"X", b"Y", b"R")]
    if xyz != [s[k] for k in ("x_hex", "y_hex", "seed_hex")]:
        fail("native positive seed/weight literals disagree with their exact receipt")
    return tuple(int(v, 16) for v in xyz)


def radix():
    count, b, B = 52, 23, 1
    while count:
        if count & 1:
            B = mul("radix power", B, b)
        count >>= 1
        if count:
            b = mul("radix square", b, b)
    if PRODUCTS != 8 or not (1 << 233) < B < (1 << 236):
        fail("radix ledger or range")
    B2 = mul("modulus square", B, B)
    B3 = mul("modulus cube", B2, B)
    M = mul("modulus sixth", B3, B3)
    if not 27 < B < M < (1 << 1412):
        fail("modulus range")
    ps = [1, B]
    for _ in range(2, 7):
        ps.append(mul("independent positional ladder", ps[-1], B))
    if ps[6] != M:
        fail("independent modulus comparison")
    return B, M, ps


def atom(ds, B, M, ps):
    h, p = ds[-1], ds[0]
    for d in reversed(ds[:-1]):
        h = watch("atom signed Horner accumulation", mul("atom signed Horner product", B, h) + d)
    for j in range(1, 6):
        p = watch("atom positional sum", p + mul("atom positional product", ds[j], ps[j]))
    if h != p or not -M < h < M:
        fail("q16 signed and positional atom check")
    carry = -1 if h < 0 else 0
    r = watch("canonical q16 atom", h + M if carry == -1 else h)
    if r != mod("independent q16 atom residue", p, M) or not 0 <= r < M:
        fail("q16 atom exact carry/range")
    return r, carry


def one_row_and_tail(a, b, c, x, y, h, M):
    level1 = mod("fueled degree-one row hop", watch("raw level one", b + b + mul("row x*c", x, c)), M)
    level0 = mod("fueled degree-two row hop", watch("raw level zero", a + a + a + a
                                                  + mul("row x*level1", x, level1)), M)
    out = mod("actual positive outer step", watch("raw actual outer step", level0 + mul("y*seed", y, h)), M)
    x2 = mod("expanded x-squared factor", mul("expanded square", x, x), M)
    xb = mul("expanded middle atom", x, b)
    full = watch("expanded weighted row", a + a + a + a + xb + xb + mul("expanded last atom", x2, c))
    other_row = mod("expanded row residue", full, M)
    other_out = mod("expanded outer step", watch("expanded row and outer sum",
                                                full + mul("independent seed*y", h, y)), M)
    if (other_row, other_out) != (level0, out):
        fail("nested and independent x-squared row or outer read differs")
    return level0, level1, out


def main():
    if sys.argv[1:] != ["q16-plus-plus-only"]:
        fail("only selector: q16-plus-plus-only")
    raw = read_pins()
    if raw[TRACE].count(b"def quadraticDoublePackedRadix : \xe2\x84\x95 := 23^52") != 1:
        fail("original radix anchor")
    if raw[TRACE].count(b"def quadraticDoublePackedModulus : \xe2\x84\x95 := quadraticDoublePackedRadix^6") != 1:
        fail("original modulus anchor")
    ds, hashes = original_atoms(raw)
    x, y, h = seed_inputs(raw)
    B, M, ps = radix()
    if not all(0 <= n < M for n in (x, y, h)):
        fail("checked positive weights and seed canonical range")
    atoms = [atom(d, B, M, ps) for d in ds]
    (a, ca), (b, cb), (c, cc) = atoms
    out0, out1, tail = one_row_and_tail(a, b, c, x, y, h, M)
    if (PRODUCTS, REMAINDERS) != (PRODUCT_CAP, REMAINDER_CAP):
        fail("exact operation ledger")
    print(json.dumps({
        "schema": "sdirk8-double-clock-packed-q16-plus-plus-v1",
        "input_pins": PINS,
        "coordinates": [[16, 0], [16, 1], [16, 2]],
        "signs": [1, 1],
        "fuel": [2, 1, 0],
        "time_width": 6,
        "source_tokens_sha256": hashes,
        "all_two_route_checks_passed": True,
        "products": PRODUCTS,
        "remainders": REMAINDERS,
        "maximum_register_bits": BITS,
        "cells": [
            {"atom_hex": hex(a), "carry": ca, "out_hex": hex(out0)},
            {"atom_hex": hex(b), "carry": cb, "out_hex": hex(out1)},
            {"atom_hex": hex(c), "carry": cc, "out_is_atom": True},
        ],
        "outer_tail_hex": hex(tail),
    }, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
