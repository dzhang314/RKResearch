#!/usr/bin/env python3
"""One bounded candidate lift for sqrt(2) and sqrt(3) mod (23^52)^6."""
from hashlib import sha256
import json
from pathlib import Path
import sys

STEM = "SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClock"
BASE = Path("ai-generated/lean/RKCert/ReviewedNative")
PINS = {
    STEM + "PackedBlock.lean": "5aaace7faa6145b198884ebd5dc659548567361b8e75221a5e41e212fcf9df36",
    STEM + "PackedTrace.lean": "e7e5198a90805bf1f410e4538e4e43aaf8c2ded2af00c6f20a6a4c42826d3c0f",
    STEM + "TerminalNorm.lean": "5f7a661bcdfbe435b282f7214c4c50b83eacf21b27a6d8ff7635da0caa18ea73",
}
DIGITS = 312
PRODUCT_CAP = 2507
EXACT_DIVISION_CAP = 624
SMALL_REMAINDER_CAP = 626
BITS_CAP = 3121
product_count = div_count = rem_count = peak_bits = 0


def stop(stage):
    raise SystemExit(stage)


def integer(stage, x):
    global peak_bits
    n = x.bit_length()
    if n > BITS_CAP:
        stop(stage + ": integer register cap")
    peak_bits = max(peak_bits, n)
    return x


def product(stage, a, b):
    global product_count
    if product_count >= PRODUCT_CAP:
        stop(stage + ": multiplication cap")
    product_count += 1
    return integer(stage, a * b)


def mod23(stage, a):
    global rem_count
    if rem_count >= SMALL_REMAINDER_CAP:
        stop(stage + ": small remainder cap")
    rem_count += 1
    return integer(stage, a % 23)


def exact_quotient(stage, a, b):
    global div_count
    if div_count >= EXACT_DIVISION_CAP or b <= 0:
        stop(stage + ": exact division cap or sign")
    div_count += 1
    q, r = divmod(a, b)
    if r != 0:
        stop(stage + ": division is not exact")
    return integer(stage, q)


def validate_sources():
    for name, wanted in PINS.items():
        with (BASE / name).open("rb") as f:
            raw = f.read(65537)
        if len(raw) > 65536 or sha256(raw).hexdigest() != wanted:
            stop(name + ": source size/hash gate")
        if name == STEM + "PackedTrace.lean":
            if raw.count(b"def quadraticDoublePackedRadix : \xe2\x84\x95 := 23^52") != 1:
                stop("packed radix source gate")
            if raw.count(b"def quadraticDoublePackedModulus : \xe2\x84\x95 := quadraticDoublePackedRadix^6") != 1:
                stop("packed modulus source gate")


def generate_modulus():
    exp, b, B = 52, 23, 1
    while exp:
        if exp & 1:
            B = product("radix product", B, b)
        exp >>= 1
        if exp:
            b = product("radix square", b, b)
    if product_count != 8 or not (1 << 233) < B < (1 << 260):
        stop("computed radix ledger or range")
    B2 = product("independent modulus square", B, B)
    B3 = product("independent modulus cube", B2, B)
    M = product("independent modulus sixth power", B3, B3)
    if product_count != 11 or not 23 < M < (1 << 1560):
        stop("computed modulus ledger or range")
    return M


def lift(d, r, e, M):
    if mod23("seed square congruence", product("seed square", r, r) - d) != 0:
        stop("root seed square")
    if mod23("derivative inverse congruence", product("seed derivative inverse", r + r, e) - 1) != 0:
        stop("root seed derivative inverse")
    m = 23
    for _ in range(1, DIGITS):
        if not 0 <= r < m < M:
            stop("before digit: root or modulus range")
        a = integer("current square difference", product("current square", r, r) - d)
        q = exact_quotient("current Hensel equation", a, m)
        c = mod23("new digit", product("linearized correction", -q, e))
        r = integer("lifted root", r + product("digit shift", m, c))
        m = product("lifted modulus", m, 23)
        if not 0 <= r < m <= M:
            stop("after digit: root or modulus range")
    if m != M:
        stop("lifted modulus differs from packed modulus")
    a = integer("endpoint square difference", product("endpoint square", r, r) - d)
    w = exact_quotient("endpoint witness", a, M)
    if a != product("endpoint witness verification", M, w) or not 0 <= w < M:
        stop("endpoint witness equality or range")
    return {
        "radicand": d,
        "digits_added": DIGITS - 1,
        "root_hex": hex(r),
        "quotient_hex": hex(w),
    }


def main():
    if sys.argv[1:] != ["roots-2-and-3-only"]:
        stop("only selector: roots-2-and-3-only")
    validate_sources()
    M = generate_modulus()
    roots = [lift(2, 5, 7, M), lift(3, 7, 5, M)]
    if (product_count, div_count, rem_count) != (PRODUCT_CAP, EXACT_DIVISION_CAP, SMALL_REMAINDER_CAP):
        stop("final exact operation ledger differs")
    print(json.dumps({
        "schema": "sdirk8-double-clock-packed-roots-v1",
        "input_pins": PINS,
        "modulus": "(23^52)^6",
        "radix": 23,
        "total_digits": DIGITS,
        "maximum_register_bits": peak_bits,
        "multiplies": product_count,
        "exact_divisions": div_count,
        "small_remainders": rem_count,
        "candidates": roots,
    }, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
