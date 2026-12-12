#!/usr/bin/env python3
"""Exact W=0 doubled signed c2.b only, in the 33-slot time quotient.

Replay the canonical degree-one W0 tape with exact denominator guards;
read P2..P6 only from their paid remainders. No time power is rebuilt.
Check the mass/strict polar stencil by two exact stock formulations.
"""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path

PREFIX = "ai-generated/lean/RKCert/ReviewedNative/"
NS = "SDIRK8CleanOpeningArchiveNearZeroQuadratic"
LEAF = NS + "W0C2MassData"
JET = NS + "JetLiteral"
INPUT = NS + "W0TapeInput"
CARRY = NS + "TimeCarry"
POWER_SPEC = (
    ("Square", 103, "b983537fc9cda416483885c30d87dd770fafc60e93f49af7fa4746c978f98f93"),
    ("Cube", 121, "57a0aba3039ac37bb498cd180dc682f83534075b00ca0e8eeb7d27fff18c812b"),
    ("Power4", 138, "68927236590d83503b5d31523800c210d6bda96444da7472423fe2a09bbdc8cd"),
    ("Power5", 156, "3e7641675adb43e7c0de73929c2e21f269cc24d181bc9fcb985a41e5050ffaa2"),
    ("Power6", 174, "35fe21de17849896179610a7c3d00ced1b311b7c0f205cde74c3a30fd1640f22"),
)
PINS = {
    INPUT: "94477cb7401250b8d25dc579d853f9bf102ab4ea5baa06c159a89c50c8ecc690",
    JET: "90f0382645f74390804ad3a45af35cfb3809493e68dbc3db3817ad6f33d1578e",
    NS + "ScaledExterior": "11b0ef7c0cef0d4980279eda13f39eea4512a1e8d9a27c72c857c922907b9b35",
    NS + "SharedExteriorPowers": "5d870a8f3b73908c57993503d1e7a93b72bc5f8a852517329ec2a8d86ffc914f",
    NS + "R0StrictBank": "bd21ac05f1914003cec83582e6ee7eb02481e38ab169aa109d676fe84547790e",
    NS + "R0MassPolarBank": "7d85ac5e71dd2caed27bdb0335028cc8ab1d3085eeebf478a7eaea6becfea582",
    NS + "W0PaidBank": "56ea9243a3a9735f791fa67da6b50f77cc105e4bc7ba4684d360d9265b5e243e",
    CARRY: "a50037d4e997cef3768a8462764df1d4faf8c6f56631071cc480419ce9944649",
    "SDIRK8CleanOpeningArchiveFrontExterior": "2aba0a90c526630bfd5d61489bf17743f14f47ca2978415fec4c4099d94e93e5",
    "SDIRK8CleanOpeningArchiveNormalizedColumns": "dc6ca2af1868e29ae2d0e3edc6926434f39c90315ae49eed0a3a207fd7b83830",
    "SDIRK8CleanOpeningArchiveExteriorPencil": "1e314aece02ccdcaa8480bb784a5430d7fe290742ff17a61278fff0aa1715c85",
    "SDIRK8CleanOpeningArchiveQ0Factor": "e95abbc41e3f05854fdb911efea42de77dc48349b94f4903ca89883bbeb45283",
    "GradedIntegralWord": "43bb9d8aa1acd82ac84b689f9fe6d0731f27d77d26f546563d0b944f9da24b9e",
    "IntegerPackedExprEquality": "6e535e8654cdabea58bce606862db5b9eb944a9d2fcf93b5a6f99393d52212ed",
    "IntegerPolyPacking": "be5b6b5b11ceed0cadff4f6506e52704644f07d27be848d382577e5a010b3227",
    "IntegerPolyRootReplay": "d7a42435ce2da4685b0a57fb85fb6dc776922be63f57536478fd7353e0a16387",
    **{NS + "W0" + k: digest for k, _, digest in POWER_SPEC},
}
DEN = 449821627807829572516
N, RAW, WL = 33, 42, 6
RADIX_BITS = 832
BASE = 1 << RADIX_BITS
CAPS = {
    "input_file_bytes": 64 * 1024, "output_total_bytes": 64 * 1024,
    "scalar_products": 17000, "packed_products": 2400, "exact_divisions": 80,
    "scalar_bits": 800, "packed_bits": 35008,
}
observed = {k: 0 for k in CAPS if not k.endswith("_bytes")}
PAIRS = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
SHIFT = tuple(5-i-j for i, j in PAIRS)
LEFT_J = ((-4, -4), (4, 8), (0, -4), (0, -12), (-4, 8), (4, -4))
# Stock quadraticSharedPairs, columns are T0 through T6.
PAIR_ROWS = (
    (0, 0, 0, 0, 4, -8, 4),
    (0, 0, 0, 8, -28, 28, -8),
    (0, 0, 8, -28, 36, -20, 4),
    (0, 0, 16, -80, 132, -80, 16),
    (0, 16, -80, 148, -128, 52, -8),
    (16, -80, 164, -176, 104, -32, 4),
)


def need(ok, message):
    if not ok:
        raise SystemExit(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pin(path, digest):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size <= CAPS["input_file_bytes"],
         f"bad input file {path}")
    data = path.read_bytes()
    need(len(data) <= CAPS["input_file_bytes"] and sha(data) == digest, f"input hash mismatch {path}")
    return data.decode("utf-8")


def guard(x, packed=False):
    tag = "packed_bits" if packed else "scalar_bits"
    n = abs(x).bit_length()
    need(n <= CAPS[tag], tag + " cap")
    observed[tag] = max(observed[tag], n)
    return x


def mul(a, b, packed=False):
    tag = "packed_products" if packed else "scalar_products"
    observed[tag] += 1
    need(observed[tag] <= CAPS[tag], tag + " cap")
    return guard(a*b, packed)


def total(xs, packed=False):
    out = 0
    for x in xs:
        out = guard(out+x, packed)
    return out


def exactdiv(num, den, where):
    need(den > 0, f"nonpositive denominator at {where}")
    observed["exact_divisions"] += 1
    need(observed["exact_divisions"] <= CAPS["exact_divisions"], "exact division cap")
    q, r = divmod(num, den)
    need(r == 0 and q > 0, f"nonexact denominator at {where}")
    return guard(q)


def before(source, begin, end):
    need(source.count(begin) == 1 and source.count(end) == 1, f"bad input anchors {begin}")
    a, b = source.index(begin)+len(begin), source.index(end)
    need(a < b, f"reversed input anchors {begin}")
    return re.sub(r"\s+", "", source[a:b])


def rows_of(body, mark, n):
    need(body.startswith("![") and body.endswith("]"), "bad vector delimiters")
    inner = body[2:-1]
    rows = re.findall(re.escape(mark) + r"\[([^\[\]]*)\]", inner)
    need(len(rows) == n and inner == ",".join(mark+"["+r+"]" for r in rows), "bad row delimiters")
    return rows


def original_tape(source, tape_source):
    need(re.findall(r"^def quadraticW0Den : ℕ := (.+)$", tape_source, re.M) == ["4*13^18"],
         "wrong W0 denominator definition")
    s = 1
    for _ in range(18):
        s = mul(s, 13)
    need(mul(4, s) == DEN and DEN > 0, "W0 denominator mismatch")
    start = "def quadraticJetLimbData : Fin 18 → Fin 4 → ℤ × ℕ :="
    rows = rows_of(before(source, start, "\nvariable {R :"), "!", 18)
    bank = [[mul(6, s)], [mul(11, s)], [0], [-s]]
    pattern = r"\((-?0x[0-9a-f]{1,55}),(0x[0-9a-f]{1,17})\)"
    for j, row in enumerate(rows):
        parts = re.findall(pattern, row)
        need(len(parts) == 4 and row == ",".join("("+a+","+h+")" for a, h in parts),
             f"bad canonical jet row {j}")
        for k, (a, h) in enumerate(parts):
            p = mul(int(a, 16), exactdiv(DEN, int(h, 16), (j, k)))
            need(abs(p).bit_length() <= 289, "canonical P1 input bit cap")
            bank[k].append(p)
    need(all(len(t) == 19 for t in bank), "canonical P1 width")
    return bank


def paid_tape(source, name, digits):
    start = f"def quadraticW0{name}Remainder : QuadraticTimeTapes :="
    stop = f"def quadraticW0{name}Carry : QuadraticTimeTapes :="
    rows = rows_of(before(source, start, stop), "", 4)
    p = []
    for row in rows:
        ts = row.split(",")
        need(len(ts) == N and all(re.fullmatch(rf"-?0x[0-9a-f]{{1,{digits}}}", t) for t in ts),
             f"bad paid {name} width/token cap")
        rr = [int(t, 16) for t in ts]
        need(all(abs(x).bit_length() <= 4*digits for x in rr), f"bad paid {name} coefficient cap")
        p.append(rr)
    return p


def conv(a, b, size):
    need(len(a)+len(b)-1 <= size, "small convolution width")
    out = [0]*size
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] = guard(out[i+j]+mul(x, y))
    return out


def stock_moments():
    # Primary path: exact factorial, not the recurrence used below.
    mass = [0]*9
    f = 1
    for j in range(1, 9):
        f = mul(f, j)
        mass[j] = exactdiv(40320, f, ("mass", j))
    return mass


def primary_weights(mass):
    M = [[mass[i+j+1] for j in range(4)] for i in range(4)]
    H = [[(mass[i+j+2], -mass[i+j+1]) for j in range(4)] for i in range(4)]
    bank = []
    for k, l in PAIRS:
        row = [[0]*WL for _ in range(2)]
        for f, (i, j) in enumerate(PAIRS):
            for e in range(2):
                d = total((mul(M[i][k], H[j][l][e]), mul(H[i][k][e], M[j][l]),
                           -mul(M[i][l], H[j][k][e]), -mul(H[i][l][e], M[j][k])))
                for h, a in enumerate(LEFT_J[f]):
                    t = SHIFT[f]+e
                    row[h][t] = guard(row[h][t]+mul(a, d))
        bank.append(row)
    return bank


def direct_weights():
    # Independent stock mass recurrence. For J=4w∧r, the
    # mixed projection is 4*(M^T w∧H^T r + H^T w∧M^T r).
    mass = [0]*9
    mass[8] = 1
    for j in range(7, 0, -1):
        mass[j] = mul(j+1, mass[j+1])
    M = [[(mass[i+j+1],) for j in range(4)] for i in range(4)]
    H = [[(mass[i+j+2], -mass[i+j+1]) for j in range(4)] for i in range(4)]
    u = (1, 1)
    hop = ((3, -1), (2, 3), (1, -3), (0, 1))
    clk = ((2, (u[0]-1, u[1])), (1, (3-mul(2, u[0]), -mul(2, u[1]))),
           (0, (u[0]-2, u[1])), (0, (0, 0)))

    def pushed(P, cols):
        w = [[0]*(3+cols) for _ in range(4)]
        r = [[[0]*(2+cols) for _ in range(2)] for _ in range(4)]
        for k in range(4):
            for i in range(4):
                t, a = hop[i]
                b, u = clk[i]
                for e, x in enumerate(P[i][k]):
                    w[k][t+e] = guard(w[k][t+e]+mul(x, a))
                    for j, y in enumerate(u):
                        r[k][j][b+e] = guard(r[k][j][b+e]+mul(x, y))
        return w, r

    mh, mr = pushed(M, 1)
    hh, hr = pushed(H, 2)
    out = []
    for k, l in PAIRS:
        row = []
        for h in range(2):
            a, b = conv(mh[k], hr[l][h], 7), conv(mh[l], hr[k][h], 7)
            c, d = conv(hh[k], mr[l][h], 7), conv(hh[l], mr[k][h], 7)
            w = [mul(4, total((x,-y,z,-u))) for x, y, z, u in zip(a,b,c,d)]
            need(w[6] == 0, "direct mixed-moment degree-six cancellation mismatch")
            row.append(w[:WL])
        out.append(row)
    return out


def unshifted_W_rows(pair_rows):
    p = pair_rows
    return [tuple(-a for a in p[i]) if i != 3 else tuple(x-y for x, y in zip(p[2], p[3]))
            for i in range(6)]


def independent_W_rows():
    # Multiply small integer cubics in a formal unit-denominator
    # opening variable. This never multiplies a paid time tape.
    a, b, c = (0, 0, -2, 2), (0, -4, 10, -4), (-4, 10, -8, 2)
    proto = (conv(a, a, 7), conv(a, b, 7), conv(a, c, 7),
             conv(b, b, 7), conv(b, c, 7), conv(c, c, 7))
    return unshifted_W_rows(proto)



def denom_powers():
    out = [1]
    for _ in range(6):
        out.append(mul(out[-1], DEN))
    return out


def scaled_bank(paid, dp):
    t = [[[dp[6]]+[0]*(N-1), [0]*N, [0]*N, [0]*N]]
    for k, p in enumerate(paid, 1):
        t.append([[mul(dp[6-k], x) for x in row]+[0]*(N-len(row)) for row in p])
    need(len(t) == 7 and all(len(row) == N and all(abs(x).bit_length() <= 696 for x in row)
                             for tape in t for row in tape), "scaled bank size/bit cap")
    return t


def W_from_bank(bank, wrows):
    return [[[total(mul(a, bank[k][h][j]) for k, a in enumerate(w) if a != 0)
              for j in range(N)] for h in range(4)] for w in wrows]


def primary_omega(q):
    a, b, c, d = q
    return [[guard(-y-w) for y, w in zip(b, d)],
            [guard(mul(-9, x)-z) for x, z in zip(a, c)],
            [guard(y+mul(9, w)) for y, w in zip(b, d)],
            [guard(x+z) for x, z in zip(a, c)]]


def primary_coordinate(paid, dp, wrows, weights):
    W = W_from_bank(scaled_bank(paid, dp), wrows)
    om = [primary_omega(w) for w in W]
    total_width = [0]*RAW
    out = [total_width.copy() for _ in range(4)]
    for i, row in enumerate(weights):
        for e, (r, s) in enumerate(zip(row[0], row[1])):
            d = SHIFT[i]+e
            dr = guard(r+r)
            for h in range(4):
                for k in range(N):
                    q = out[h][d+k]
                    # The whole column 2, not the left input, carries the minus sign.
                    out[h][d+k] = total((q, -mul(dr, W[i][h][k]), -mul(s, om[i][h][k])))
    return [x[:N] for x in out], [x[N:] for x in out]


def pack(tape):
    need(len(tape) <= RAW, "packed leaf width")
    r = 0
    for x in reversed(tape):
        r = guard(mul(r, BASE, True)+x, True)
    return r


def packshift(x, n):
    return guard(x << (RADIX_BITS*n), True)


def packed_omega(q):
    # Independent raw z-degree projection: multiply by z^3 - 9z,
    # then fold every degree >=4 using z^4 = 10 z^2 - 1.
    raw = [0]*7
    for j, x in enumerate(q):
        raw[j+3] = guard(raw[j+3]+x, True)
        raw[j+1] = guard(raw[j+1]+mul(-9, x, True), True)
    for j in (6, 5, 4):
        c = raw[j]
        raw[j-2] = guard(raw[j-2]+mul(10, c, True), True)
        raw[j-4] = guard(raw[j-4]-c, True)
        raw[j] = 0
    return raw[:4]


def norm(tape):
    return total(abs(x) for x in tape)


def check_packed(paid, dp, official_wrows, direct_wrows, weights, rem, carry):
    # The time Horner path starts again from the accepted paid atoms.
    # Clause-by-clause bound uses the nested stock expression, not the
    # possibly smaller abs norm of a precombined right tape.
    P = [[dp[6], 0, 0, 0]]
    Tnorm = [[dp[6], 0, 0, 0]]
    for k, p in enumerate(paid, 1):
        P.append([mul(dp[6-k], pack(r), True) for r in p])
        Tnorm.append([mul(dp[6-k], norm(r)) for r in p])
    Wp = [[total((mul(a, P[k][h], True) for k, a in enumerate(w) if a != 0), True)
           for h in range(4)] for w in direct_wrows]
    Wn = [[total(mul(abs(a), Tnorm[k][h]) for k, a in enumerate(w) if a != 0)
           for h in range(4)] for w in official_wrows]
    Op = [packed_omega(q) for q in Wp]
    On = [[total((b, d)), total((mul(9, a), c)), total((b, mul(9, d))), total((a, c))]
          for a, b, c, d in Wn]
    weights2 = [([guard(x+x) for x in r], s) for r, s in weights]
    wp = [(pack(r), pack(s)) for r, s in weights2]
    wn = [(norm(r), norm(s)) for r, s in weights2]
    bounds = []
    for h in range(4):
        lhs = -total((packshift(total((mul(r, Wp[i][h], True), mul(s, Op[i][h], True)), True), SHIFT[i])
                      for i, (r, s) in enumerate(wp)), True)
        rhs = total((pack(rem[h]), packshift(pack(carry[h]), N)), True)
        need(lhs == rhs, f"independent signed packed mismatch in limb {h}")
        nb = total(total((mul(r, Wn[i][h]), mul(s, On[i][h]))) for i, (r, s) in enumerate(wn))
        bound = total((nb, norm(rem[h]), norm(carry[h])))
        need(bound < BASE, f"stock strict packed norm bound in limb {h}")
        bounds.append(bound.bit_length())
    return bounds


def fmt_list(row):
    return "[" + ",".join(("-" if n < 0 else "")+hex(abs(n)) for n in row) + "]"


def fmt_vec(items):
    return "!["+",\n  ".join(items)+"]"


def emit(weights, rem, carry):
    ws = fmt_vec(fmt_vec(fmt_list(x) for x in row) for row in weights)
    rs = fmt_vec(fmt_list(x) for x in rem)
    cs = fmt_vec(fmt_list(x) for x in carry)
    return f"""module

public import RKCert.ReviewedNative.{CARRY}

@[expose] public section

/-! Data only: short mass/strict polar weights and the candidate
doubled signed W=0 c2.b carry window. No equality asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticW0C2MassBase : ℕ := {hex(BASE)}

def quadraticW0C2MassWeights : Fin 6→Fin 2→ZP :=
  {ws}

def quadraticW0C2MassRemainder : QuadraticTimeTapes :=
  {rs}

def quadraticW0C2MassCarry : QuadraticTimeTapes :=
  {cs}

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
""".encode("utf-8")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    out = args.out
    need(out.is_absolute() and out.parent.is_dir() and not out.parent.is_symlink() and
         not os.path.lexists(out), "output must be absolute, isolated and absent")
    input_paths = {PREFIX+n+".lean": h for n, h in PINS.items()}
    need(len(input_paths) == 21, "input manifest size")
    files = {n: pin(args.repo/(PREFIX+n+".lean"), h) for n, h in PINS.items()}
    paid = [original_tape(files[JET], files[INPUT])]
    for n, digits, _ in POWER_SPEC:
        paid.append(paid_tape(files[NS+"W0"+n], n, digits))
    need([len(bank[0]) for bank in paid] == [19,33,33,33,33,33], "paid tape dimensions")
    # The cold direct stock path checks all 6×2×6 weights, not just a
    # single evaluation, and runs before any paid tape is operated on.
    primary = primary_weights(stock_moments())
    direct = direct_weights()
    need(primary == direct, "independent direct stock mass/strict polar stencil mismatch")
    need(all(abs(x).bit_length() <= 46 for row in primary for p in row for x in p),
         "short projected moment bit cap")
    wrows = unshifted_W_rows(PAIR_ROWS)
    direct_wrows = independent_W_rows()
    need(wrows == direct_wrows, "independent integer cubic expansion mismatch")
    dp = denom_powers()
    rem, carry = primary_coordinate(paid, dp, wrows, primary)
    need(len(rem) == len(carry) == 4 and all(len(x) == N for x in rem) and
         all(len(x) == RAW-N for x in carry), "candidate widths")
    bound_bits = check_packed(paid, dp, wrows, direct_wrows, direct, rem, carry)
    need(observed["exact_divisions"] == 80, "unexpected exact-division count")
    candidate = emit(primary, rem, carry)
    name = LEAF+".lean"
    order = f"{sha(candidate)}  {PREFIX}{name}\n".encode("ascii")
    result = {
        "selector": "W0 doubled signed c2.b only",
        "scope": "exact candidate data, no Lean, determinant, residual, or old carry replay",
        "input_pins": input_paths, "generator_sha256": sha(Path(__file__).read_bytes()),
        "denominator": DEN, "input_denominator_powers": [1,2,3,4,5,6],
        "right_W_denominator_power": 6, "left_doubling": 2,
        "exact_input_divisions": {"canonical_P1": 72, "integral_mass": 8},
        "moment_stencil_checked_slots": [6,2,6], "field_limb_count": 4,
        "strict_bound_bits": bound_bits, "radix_exponent": RADIX_BITS,
        "widths": {"inputs": [19,33,33,33,33,33], "weight": WL, "right_max_shift": 4,
                   "raw": RAW, "residue": N, "carry": RAW-N},
        "caps": CAPS, "observed": observed, "lean_sha256": sha(candidate), "order_sha256": sha(order),
        "stencil_sha256": sha(json.dumps(primary, separators=(",", ":")).encode("ascii")),
    }
    receipt = (json.dumps(result, indent=2, sort_keys=True)+"\n").encode("utf-8")
    need(len(candidate)+len(order)+len(receipt) <= CAPS["output_total_bytes"], "output byte cap")
    out.mkdir(exist_ok=False)
    for filename, data in ((name, candidate), ("ORDER.sha256", order), ("receipt.json", receipt)):
        with (out/filename).open("xb") as f:
            f.write(data)
    print(json.dumps({"selector": "W0 doubled signed c2.b", "observed": observed,
                      "lean_sha256": sha(candidate), "order_sha256": sha(order),
                      "receipt_sha256": sha(receipt)}, sort_keys=True))


if __name__ == "__main__":
    main()
