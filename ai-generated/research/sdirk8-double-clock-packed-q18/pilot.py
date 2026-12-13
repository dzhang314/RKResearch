#!/usr/bin/env python3
"""The original q18 atom, six signed inputs, two exact evaluation formulas."""
from hashlib import sha256
import json
from pathlib import Path
import re

SRC = Path("ai-generated/lean/RKCert/ReviewedNative")
STEM = "SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClock"
P18 = "SDIRK8ValuationClockP18.lean"
PINS = {
    P18: "0ff4106abef02ca7895b17e6b67d7088953d00c3c515e8ae71f637255b3bcea8",
    "IntegerPolyRootReplay.lean": "d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
    STEM + "LiteralStages.lean": "9296239ee51ca00eb4678a9997bf94c7c6ea981c5ca73dc88cc73ce1490dd29d",
    STEM + "AtomBound.lean": "667e5bedd5981a36550926c0bd19a79a655d950a46644b94f45929e54a59a67b",
    STEM + "TerminalNorm.lean": "5f7a661bcdfbe435b282f7214c4c50b83eacf21b27a6d8ff7635da0caa18ea73",
}
READ_CAP = 64 * 1024
PRODUCT_CAP = 23
REMAINDER_CAP = 2
BITS_CAP = 1561
BITS = 0
PRODUCTS = 0
REMAINDERS = 0


def fail(stage):
    raise SystemExit(stage)


def watch(stage, x):
    global BITS
    size = x.bit_length()
    if size > BITS_CAP:
        fail(stage + ": integer register cap")
    BITS = max(BITS, size)
    return x


def mul(stage, a, b):
    global PRODUCTS
    if PRODUCTS >= PRODUCT_CAP:
        fail(stage + ": product cap")
    PRODUCTS += 1
    return watch(stage, a * b)


def mod(stage, a, m):
    global REMAINDERS
    if REMAINDERS >= REMAINDER_CAP:
        fail(stage + ": remainder cap")
    REMAINDERS += 1
    return watch(stage, a % m)


def pinned(file, digest):
    with (SRC / file).open("rb") as f:
        s = f.read(READ_CAP + 1)
    if len(s) > READ_CAP or sha256(s).hexdigest() != digest:
        fail(file + ": source size/hash gate")
    return s


original = b""
for file, digest in PINS.items():
    raw = pinned(file, digest)
    if file == P18:
        original = raw
    if file == STEM + "LiteralStages.lean":
        if raw.count(b"def quadraticDoubleHigh18 : ZP := SymmetricSource.q18.getD 0 []") != 1:
            fail("q18 alias gate")
    if file == STEM + "TerminalNorm.lean":
        if raw.count(b"quadraticDoubleTerminalRefZeroR<(23:\xe2\x84\x95)^52") != 1:
            fail("radix in accepted norm gate")

anchor = b"def q18 : List ZP:=\n  [["
if original.count(anchor) != 1:
    fail("q18 singleton-source entry gate")
piece = original.split(anchor, 1)[1][:192]
m = re.match(rb"((?:(?:0|-?[1-9][0-9]{0,23}),){6})", piece)
if m is None:
    fail("q18 six-token boundary gate")
tokens = m.group(1)
digits = tuple(int(s) for s in tokens[:-1].split(b","))
if len(digits) != 6 or any(abs(d) > (1 << 77) for d in digits):
    fail("q18 six signed input bound gate")
for d in digits:
    watch("source digit", d)

k = 52
x = 23
B = 1
while k:
    if k & 1:
        B = mul("radix ladder product", B, x)
    k >>= 1
    if k:
        x = mul("radix ladder square", x, x)
if PRODUCTS != 8 or not 1 < B < (1 << 260):
    fail("radix ledger/range gate")

h = digits[-1]
for d in reversed(digits[:-1]):
    h = watch("signed Horner sum", mul("signed Horner product", h, B) + d)

d = digits[0]
p = B
for i in range(1, 6):
    d = watch("independent positional sum", d + mul("independent coefficient product", digits[i], p))
    p = mul("positional power ladder", p, B)
M = p
if h != d or not 0 < M < (1 << 1560):
    fail("raw evaluator equality / modulus gate")

a = mod("signed Horner remainder", h, M)
b = mod("independent positional remainder", d, M)
if a != b or not 0 <= a < M or PRODUCTS != PRODUCT_CAP or REMAINDERS != REMAINDER_CAP:
    fail("two formula canonical reduction / exact operation ledger gate")

print(json.dumps({
    "schema": "sdirk8-w0-clock-q18-residue-pilot-v1",
    "coordinate": [18, 0],
    "atom_width": 6,
    "radix": "23^52",
    "modulus": "(23^52)^6",
    "input_pins": PINS,
    "source_token_sha256": sha256(tokens).hexdigest(),
    "slot_comparisons": 6,
    "raw_evaluators_equal": True,
    "canonical_remainders_equal": True,
    "products": PRODUCTS,
    "remainders": REMAINDERS,
    "maximum_register_bits": BITS,
    "maximum_source_digit_bits": max(abs(s).bit_length() for s in digits),
    "raw_value_bits": h.bit_length(),
    "modulus_bits": M.bit_length(),
    "candidate_hex": hex(a),
}, sort_keys=True, separators=(",", ":")))
