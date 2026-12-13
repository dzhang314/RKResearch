#!/usr/bin/env python3
"""Exclusive bounded pilots: q15 width four OR modular sample-zero real sanity."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

DIR = "ai-generated/lean/RKCert/ReviewedNative/"
STEM = "SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClock"
AR = "ai-generated/research/sdirk8-double-clock-packed-"
P0 = "SDIRK8ValuationClockP"
PREFIX = tuple(DIR + f"{P0}{i:02d}.lean" for i in range(16))
PREFIX_HASHES = (
    "e450c36a068fb4bef968f4335fa045025f123cb6733e93dc1dcaf9b2344dfc6a",
    "3d2d34022ebc45d4d842039f1d6b26e2e572d47914127fdedcd25de059ed6f7a",
    "d1da8ad9b5dd2d190d3096b262b4e9cfec01f65b7111ea652d09229300eb3f9b",
    "9a0d953572b881c2e0ef69f131178bba8d37c8bc4ee462a582c2736d877e2e04",
    "fff1fd8ff966fbea821e180704033c2b8ab200120e549435dd896b0c0bf3315a",
    "8114d3ec2ba15a318b6708b87fc7bfda882e2c4d373d72a5406079a87ac7fa90",
    "797ba4171acded642d1ba1d2243f6a61e4a7c113edde0929b70057bfd22e90aa",
    "7accf3df20fbe0838d322425fb9b81f9c93496e2a0e374c6f929e95dca1b4ff9",
    "a027e6720d1b5e2e9fc13d30c3ac7df0edc574d23ed1b1d8a725ea43238133fd",
    "5d6a9b68b4d05dfa5372b8128a205f7993b7ea5b77463cd12e2be70ec5854a6e",
    "b5342c30040822715fea24a6edbed28b12ecffb26739192f9ecbb0639ca15fc0",
    "7b4735bce4387d2b41f63761e0d5c761633426f6fcaeee4c2e38c7bf673bb20f",
    "416a90e3e8ac4f80f379b7296740282ccc67b225af7f715bff5edfd52090b4c8",
    "0d33139973989e168e66cd6dac4fe9ce0e8b6be3e917dda1ec0553625ed66dc3",
    "7897ef30fdb63cf2d2d6b8acc70ed611ef81da211b3b71015fcec9f722bd92bf",
    "05050ba16a8128b6ef2aba1fa8e92f2e552a7f2bd02ac01dae795405c85bcc93",
)
DECK = DIR + "SDIRK8ValuationClockTensor.lean"
TRACE = DIR + STEM + "PackedTrace.lean"
IMAGE = DIR + STEM + "ZeroImageRead.lean"
POSITIVE = DIR + STEM + "PackedQ16One.lean"
WEIGHTS = DIR + STEM + "PackedSeedOneData.lean"
CASE = DIR + STEM + "PackedTailCase.lean"
REF = DIR + STEM + "ReferenceData.lean"
RP16 = AR + "q16-plus-plus/receipt.json"
RP17 = AR + "seed-plus-plus/receipt.json"
RN16 = AR + "q16-three-signs/receipt.json"
TAIL_NAMES = ("PlusMinus", "MinusPlus", "MinusMinus")
TAILS = tuple(DIR + STEM + "PackedTail" + n + ".lean" for n in TAIL_NAMES)
COMMON_PINS = {
    DECK: "65ee6ccfec62e46611834036ce90bf7d4c9a236ed06a073267f94aa898adf1de",
    TRACE: "e7e5198a90805bf1f410e4538e4e43aaf8c2ded2af00c6f20a6a4c42826d3c0f",
    IMAGE: "1f0e8b2e7b8b0e5061ad9f6cbc0e17f6a1ec5c88814236e98bfeb519bb8913e5",
    POSITIVE: "492e3fc606bda7fb2db42f1949fe4202515e046a9636787965b2cf06737716ca",
    WEIGHTS: "857c6083e40debf3870386d150b92439e56de7735777e4d850927a5ed486b6cc",
    DIR + STEM + "WidthSix.lean": "bd36bcebddaa26b901e2a15bcdabc80bb30e03b4afe431d6ba106c42cda3d62f",
    DIR + STEM + "LiteralStages.lean": "9296239ee51ca00eb4678a9997bf94c7c6ea981c5ca73dc88cc73ce1490dd29d",
    DIR + "IntegerPolyRootReplay.lean": "d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
    RP16: "54c642794da9dd92ac4c9ca8cd34871532e60a38e6a978bc6fe7ef811e212089",
    RP17: "49f18b4310fd8619c8bd2168e4f89111922b92b1b3ae5d555675d56680f4ea60",
}
Q15_PINS = {
    **COMMON_PINS,
    PREFIX[-1]: PREFIX_HASHES[-1],
    DIR + STEM + "PackedRowCertificate.lean": "49aa332ccc0aacb77fe608a1788de2aaa80e289fafbaa1ba37d99efc5593ca22",
    DIR + STEM + "PackedTailSignsFit.lean": "8ca5d87895faed71745bc3de49660e2b70c4d49d47f5a3adcbe1ffb026c5c869",
}
TERMINAL_PINS = {
    **COMMON_PINS,
    **dict(zip(PREFIX, PREFIX_HASHES)),
    RN16: "380397485f9ac3e157812bded271ef7ae3af74163a2dd50e421f62997980466f",
    CASE: "4b0acbbf0bad8548e6d5b3ddad67426102797cdd672e801e9d614a19d87313b4",
    TAILS[0]: "fc0df092fd23d4cfa19b4a564f56252dcb0b8aca346a96a5faa641e4de7ea822",
    TAILS[1]: "f20238e011ffb735f21878e81f7f17ffbc456100023e214d015fbbb7596448a7",
    TAILS[2]: "cbf422b1b482ace4d3efe54481572813d00627bc48adea352b4ed2524e980335",
    REF: "f2b9f042f670b40a0e3f463412b8bd92c09eaf79ae8c64981c6f522b04f578de",
    DIR + STEM + "TerminalNorm.lean": "5f7a661bcdfbe435b282f7214c4c50b83eacf21b27a6d8ff7635da0caa18ea73",
    DIR + STEM + "PrefixGuards.lean": "fe0535fc14972d9650cd23d6c3d6f2c8714f7be111feb5d1e67306978e5f3c36",
    DIR + STEM + "TerminalTape.lean": "d813b508c3e31caea7b6d42cfc07254aa120c4ddf1f0bdc4d9f03ccbe4bbff7d",
    DIR + STEM + "PackedRootTwo.lean": "f26da1f9e7bd487d5aabbcad5cf388e12f68d934c4f735f7e488279a9860d1d6",
    DIR + STEM + "PackedRootThree.lean": "82ef7f88b79db94937932082a3e34b93672bba83d2d9e40c22947e8a7582ff35",
}
HEX = rb"0x(?:0|[1-9a-f][0-9a-f]{0,389})"
DEC6 = rb"((?:(?:0|-?[1-9][0-9]{0,23}),){6})"
CAP_FILE = 16384


def fail(stage):
    raise SystemExit(stage)


class Meter:
    def __init__(self, caps):
        self.caps = caps
        self.products = self.remainders = self.shifts = self.bits = 0

    def guard(self, stage, v):
        b = v.bit_length()
        if b > self.caps[3]:
            fail(stage + ": integer register cap")
        self.bits = max(self.bits, b)
        return v

    def mul(self, stage, a, b):
        if self.products >= self.caps[0]:
            fail(stage + ": product cap")
        self.products += 1
        return self.guard(stage, a * b)

    def mod(self, stage, a, M):
        if self.remainders >= self.caps[1]:
            fail(stage + ": remainder cap")
        self.remainders += 1
        return self.guard(stage, a % M)

    def shift(self, stage, a, k):
        if self.shifts >= self.caps[2] or not 0 <= k <= 18:
            fail(stage + ": shift cap or exponent cap")
        self.shifts += 1
        return self.guard(stage, a << k)

    def stats(self):
        if (self.products, self.remainders, self.shifts) != self.caps[:3]:
            fail("exact products / remainders / shifts ledger")
        return {"products": self.products, "remainders": self.remainders, "shifts": self.shifts,
                "maximum_register_bits": self.bits}


def pins_check(pins, max_bytes, max_files):
    if len(pins) != max_files:
        fail("complete selector-specific pin count")
    paid, total = {}, 0
    for path, wanted in pins.items():
        with Path(path).open("rb") as f:
            raw = f.read(CAP_FILE + 1)
        total += len(raw)
        if len(raw) > CAP_FILE or total > max_bytes:
            fail(path + ": file or total input bytes cap")
        if sha256(raw).hexdigest() != wanted:
            fail(path + ": exact input bytes pin")
        paid[path] = raw
    deck = b"def coefficients : List (List ZP) :=\n  [" + b",".join(f"q{i}".encode() for i in range(19)) + b"]"
    if paid[DECK].count(deck) != 1:
        fail("original ordered triangular deck anchor")
    if paid[IMAGE].count(b"18 (SymmetricSource.coefficients.take 16) (quadraticDoubleZeroImageTail a b g)") != 1:
        fail("original prefix and H16 boundary anchor")
    if paid[TRACE].count(b"def quadraticDoublePackedRadix : \xe2\x84\x95 := 23^52") != 1:
        fail("original radix anchor")
    if paid[TRACE].count(b"def quadraticDoublePackedModulus : \xe2\x84\x95 := quadraticDoublePackedRadix^6") != 1:
        fail("original modulus anchor")
    return paid, total


def named_hex(s, name):
    pattern = rb"(?m)^def " + re.escape(name) + rb" : \xe2\x84\xa4 :=[ \n]+(" + HEX + rb")$"
    if len(matches := re.findall(pattern, s)) != 1:
        fail(name.decode() + ": exact lexical literal")
    return matches[0].decode("ascii")


def positive(paid):
    x, y = [named_hex(paid[WEIGHTS], b"quadraticDoublePackedSeedOne" + k) for k in (b"X", b"Y")]
    h = named_hex(paid[POSITIVE], b"quadraticDoublePackedQ16OneOut")
    seed, tail = json.loads(paid[RP17]), json.loads(paid[RP16])
    if (seed["schema"] != "sdirk8-double-clock-packed-seed-plus-plus-v1" or seed["signs"] != [1, 1]
            or (seed["x_hex"], seed["y_hex"]) != (x, y)):
        fail("positive weight input receipt mismatch")
    if (tail["schema"] != "sdirk8-double-clock-packed-q16-plus-plus-v1" or tail["signs"] != [1, 1]
            or tail["outer_tail_hex"] != h):
        fail("positive checked H16 input receipt mismatch")
    return tuple(int(v, 16) for v in (x, y, h))


def all_signs(paid):
    others = json.loads(paid[RN16])
    if (others["schema"] != "sdirk8-double-clock-packed-q16-three-signs-v1" or others["last_band"] != 16
            or [u["signs"] for u in others["signed_results"]] != [[1, -1], [-1, 1], [-1, -1]]):
        fail("remaining three accepted H16 receipt shapes")
    header = b"structure QuadraticDoublePackedTailCase where\n  x : \xe2\x84\xa4\n  y : \xe2\x84\xa4\n"
    if paid[CASE].count(header + b"  seed : \xe2\x84\xa4\n  row : \xe2\x84\xa4\n  mid : \xe2\x84\xa4\n  out : \xe2\x84\xa4") != 1:
        fail("exact field order of the checked three-sign case")
    inputs = [positive(paid)]
    for name, path, vals in zip(TAIL_NAMES, TAILS, others["signed_results"], strict=True):
        expected = [vals[k].encode("ascii") for k in ("x_hex", "y_hex", "h17_hex", "row16_hex", "mid16_hex", "h16_hex")]
        literal = (b"def quadraticDoublePackedTail" + name.encode() + b" : QuadraticDoublePackedTailCase :=\n"
                   + "  ⟨".encode() + b",\n   ".join(expected) + "⟩\n".encode())
        if any(re.fullmatch(HEX, t) is None for t in expected) or paid[path].count(literal) != 1:
            fail(name + ": checked source case and receipt differ")
        inputs.append(tuple(int(expected[i], 16) for i in (0, 1, 5)))
    return inputs


def original_band(paid, i):
    src = paid[PREFIX[i]]
    anchor = f"def q{i} : List ZP:=\n  [[".encode()
    if src.count(anchor) != 1:
        fail(f"q{i}: literal list entry")
    body, delim, end = src.partition(anchor)[2].partition(b"]]\n")
    if not delim or not end.lstrip().startswith(b"end RKResearch.Certified.Graded.DepthNine.RegularClock.SymmetricSource"):
        fail(f"q{i}: literal list closing boundary")
    atoms = body.split(b"],\n  [")
    if len(atoms) != 19 - i:
        fail(f"q{i}: actual source row length")
    digits, buckets = [], []
    for j, atom in enumerate(atoms):
        m = re.match(DEC6, atom[:192])
        if m is None:
            fail(f"q{i}/{j}: six original signed digits")
        t = m.group(1)
        s = tuple(int(x) for x in t[:-1].split(b","))
        if len(s) != 6 or any(abs(x) > (1 << 77) for x in s):
            fail(f"q{i}/{j}: signed source digit bound")
        digits.append(s)
        buckets.append(sha256(t).hexdigest())
    return digits, buckets


def radix(z):
    e, p, B = 52, 23, 1
    while e:
        if e & 1:
            B = z.mul("radix binary product", B, p)
        e >>= 1
        if e:
            p = z.mul("radix binary square", p, p)
    if z.products != 8 or not (1 << 233) < B < (1 << 236):
        fail("radix range and binary ladder")
    B2 = z.mul("modulus square", B, B)
    B3 = z.mul("modulus cube", B2, B)
    M = z.mul("modulus sixth", B3, B3)
    if not 27 < B < M < (1 << 1412):
        fail("actual modulus range")
    bp = [1, B]
    for _ in range(2, 7):
        bp.append(z.mul("independent positional ladder", bp[-1], B))
    if bp[6] != M or z.products != 16:
        fail("modulus ladder equality and count")
    return B, M, bp


def original_atom(z, digits, B, M, bp, both_remainders):
    h = digits[-1]
    for d in reversed(digits[:-1]):
        h = z.guard("time Horner sum", z.mul("time Horner product", B, h) + d)
    a = digits[0]
    for k in range(1, 6):
        a = z.guard("independent time positional sum", a + z.mul("time positional product", digits[k], bp[k]))
    if h != a or not -M < h < M:
        fail("unreduced time Horner/positional equality or carry range")
    c = -1 if h < 0 else 0
    v = z.guard("atom direct canonical carry", h + M if c == -1 else h)
    if both_remainders and v != z.mod("time Horner residue", h, M):
        fail("time Horner exact modulo read")
    w = z.mod("independent time positional residue", a, M)
    if v != w:
        fail("independent time positional residue differs")
    return v, w, c


def nested_row(z, coeff, n, x, M):
    if len(coeff) != n+1:
        fail("nested row length/fuel")
    rev = [coeff[-1]]
    for j in range(n-1, -1, -1):
        left = z.shift("nested power of two", coeff[j], n-j)
        v = z.guard("nested affine row sum", left + z.mul("nested row step", x, rev[-1]))
        rev.append(z.mod("nested row remainder", v, M))
    return list(reversed(rev))


def ring_powers(z, x, n, M):
    vals = [1, x]
    for _ in range(2, n+1):
        vals.append(z.mod("expanded power remainder", z.mul("expanded power", vals[-1], x), M))
    return vals


def expanded_row(z, coeff, n, xp, omit_first_product):
    if len(coeff) != n+1 or len(xp) <= n:
        fail("expanded row shape/fuel")
    total = 0
    for j, v in enumerate(coeff):
        p = v if omit_first_product and j == 0 else z.mul("expanded row atom product", v, xp[j])
        term = z.shift("expanded power of two", p, n-j)
        total = z.guard("expanded row accumulation", total + term)
    return total


def outer(z, row, y, h, M):
    return z.mod("outer reduced carry", z.guard("outer raw carry", row + z.mul("outer y times prior tail", y, h)), M)


def q15():
    z = Meter((66, 12, 7, 2828))
    src, total = pins_check(Q15_PINS, 65536, 13)
    x, y, h = positive(src)
    B, M, bp = radix(z)
    if not all(0 <= w < M for w in (x, y, h)):
        fail("positive weights and H16 canonical range")
    ds, hashes = original_band(src, 15)
    paid = [original_atom(z, d, B, M, bp, False) for d in ds]
    inner = nested_row(z, [u[0] for u in paid], 3, x, M)
    H = outer(z, inner[0], y, h, M)
    xp = ring_powers(z, x, 3, M)
    exp = expanded_row(z, [u[1] for u in paid], 3, xp, True)
    if (z.mod("expanded q15 row residue", exp, M), outer(z, exp, y, h, M)) != (inner[0], H):
        fail("expanded and nested original q15 row/outer differ")
    cells = [{"atom_hex": hex(v), "carry": c, "out_hex": hex(inner[i])}
             if i < 3 else {"atom_hex": hex(v), "carry": c, "out_is_atom": True}
             for i, (v, _, c) in enumerate(paid)]
    return {"schema": "sdirk8-double-clock-packed-q15-width-four-v1", "signs": [1, 1], "last_band": 15,
            "time_width": 6, "fuel": [3, 2, 1, 0], "source_tokens_sha256": hashes,
            "all_two_route_checks_passed": True, "cells": cells, "outer_tail_hex": hex(H),
            "total_input_bytes": total, "input_pins": Q15_PINS, **z.stats()}


def ref_real(paid):
    m = re.findall(rb"(?m)^def quadraticDoubleRefZero : QuadraticDoubleZ4 := \xe2\x9f\xa8(-?[0-9]{1,20}),", paid[REF])
    if len(m) != 1:
        fail("unchanged characteristic-zero reference real coordinate")
    v = int(m[0])
    if abs(v) > (1 << 56):
        fail("reference real coordinate bound")
    return v


def terminal():
    z = Meter((3525, 1303, 1409, 2848))
    src, total = pins_check(TERMINAL_PINS, 327680, 37)
    inputs = all_signs(src)
    B, M, bp = radix(z)
    if any(not 0 <= u < M for triple in inputs for u in triple):
        fail("all four checked weights/H16 canonical ranges")
    rows_h, rows_p, atom_count = [], [], 0
    for i in range(16):
        ds, _ = original_band(src, i)
        atoms = [original_atom(z, d, B, M, bp, True) for d in ds]
        atom_count += len(atoms)
        rows_h.append([v for v, _, _ in atoms])
        rows_p.append([w for _, w, _ in atoms])
    if atom_count != 184:
        fail("original 16-band total atom count")
    all_h, all_p = [], []
    for index, (x, y, h16) in enumerate(inputs):
        h = h16
        for i in reversed(range(16)):
            v = nested_row(z, rows_h[i], 18-i, x, M)[0]
            h = outer(z, v, y, h, M)
        xp, yp = ring_powers(z, x, 18, M), ring_powers(z, y, 16, M)
        ep = 0
        for i in range(16):
            row = z.mod("independently expanded row residue", expanded_row(z, rows_p[i], 18-i, xp, False), M)
            ep = z.guard("independent outer power sum", ep + z.mul("outer monomial product", yp[i], row))
        p = z.mod("independent entire prefix residue",
                  z.guard("independent prefix-plus-tail power sum", ep + z.mul("outer H16 monomial", yp[16], h16)), M)
        if h != p:
            fail(f"signed image {index}: nested and explicitly expanded paths disagree")
        all_h.append(h)
        all_p.append(p)
    real = z.mod("four nested images", sum(all_h), M)
    other = z.mod("four expanded images", sum(all_p), M)
    if real != other:
        fail("the two real traces disagree")
    expected = z.mod("real reference trace residue",
                     z.shift("four times the lone real reference rail",
                             z.mul("time-five reference monomial", ref_real(src), bp[5]), 2), M)
    # No sign output, terminal limb, comparison for another rail, or Lean is emitted.
    return {"schema": "sdirk8-double-clock-sample-zero-real-terminal-sanity-v1",
            "status": "matched" if real == expected else "reference-mismatch",
            "theorem_claimed": False, "paths_agree": True, "trace_rail": "sample-zero-real-only",
            "source_atoms": atom_count, "signed_input_digits": 6*atom_count, "suffixes_reused": 4,
            "trace_sha256": sha256(hex(real).encode()).hexdigest(),
            "expected_sha256": sha256(hex(expected).encode()).hexdigest(),
            "total_input_bytes": total, "input_pins": TERMINAL_PINS, **z.stats()}


def main():
    if sys.argv[1:] == ["q15-width-four-positive-only"]:
        out = q15()
    elif sys.argv[1:] == ["sample-zero-real-terminal-sanity-only"]:
        out = terminal()
    else:
        fail("one exclusive selector required")
    print(json.dumps(out, sort_keys=True, separators=(",", ":")))
    if out.get("status") == "reference-mismatch":
        raise SystemExit(2)


if __name__ == "__main__":
    main()
