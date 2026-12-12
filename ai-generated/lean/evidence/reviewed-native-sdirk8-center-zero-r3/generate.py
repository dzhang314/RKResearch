#!/usr/bin/env python3
"""One center-zero R3 residue carry, using only the nine checked source lists."""
import ast
from hashlib import sha256
from itertools import permutations, zip_longest
import json
from pathlib import Path
import re
import sys

P = 1031
BASE = 2**30
MAX_SLOTS = 23
EXPECTED = [882, 754, 322]
PREVIOUS_PURE_OUTPUT = "828fcd294b60afe822d8d81fc930456fc29a950a10a7af77067429baa47cf738"
CENTER = "SDIRK8CleanOpeningArchiveVerticalCenter0"
PINS = {
    "Column0": "8102ab555d4c3f9f9a300a0d035f28d395364511485d819bc0250838dfc89be5",
    "Column1": "c2de06c8375a7d5ccfe932bc4015282afedd07f62078cf9b81f5d13e33029dda",
    "Column2A": "5ef48e487b5f5755c4947f927bc987a533a308087c04f3edacaa8fe483fb3032",
    "Column2Tail": "9f5387aac671ca870409cbdd9982ac678d1e2c48b6631ddf2ced597017481b4f",
    "R2ResidueUnit": "6ecf83646ed39374f4d90428d731b600294b1b8ee1a19b3527db6ba84f2b0605",
    "FourthCofactorRead": "e746f280406cdcd4b1c4e288e9cb53bd198f804fc8a33258852ddc3500f72cba",
}
SOURCE_OUT = CENTER+"R3ResidueCarry.lean"

assert len(sys.argv) == 4 and not sys.flags.optimize
repo = Path(sys.argv[1]).resolve()
verified_read = Path(sys.argv[2]).resolve()
out = Path(sys.argv[3]).resolve()
base_path = repo / "ai-generated/lean/RKCert/ReviewedNative"
assert not out.exists() and repo not in out.parents and out != repo
inputs = {}
for key, pin in PINS.items():
    path = verified_read if key == "FourthCofactorRead" else base_path / (CENTER+key+".lean")
    assert path.name == CENTER+key+".lean"
    data = path.read_bytes()
    assert sha256(data).hexdigest() == pin, key
    inputs[key] = data.decode("utf-8")

def literal(key, name):
    pat = r"^def "+name+r" : [^=\n]+:= !?(\[[^\n]+\])$"
    found = re.search(pat, inputs[key], re.M)
    assert found is not None, key+"."+name
    return ast.literal_eval(found[1])

c = literal("R2ResidueUnit", "orientedMonic")
assert c == [565, 675, 284, 1]
columns = (
    literal("Column0", "column0Data"),
    literal("Column1", "column1Data"),
    [literal("Column2A", "column2aData")] + literal("Column2Tail", "column2TailData"),
)
assert [[len(x) for x in col] for col in columns] == [[10, 9, 9], [10, 9, 9], [7, 6, 6]]
assert all(type(a) is int for col in columns for xs in col for a in xs)

def trim(xs):
    xs = list(xs)
    while len(xs) > 1 and xs[-1] == 0:
        xs.pop()
    return xs

def plus(a, b, sign=1):
    return trim(x+sign*y for x,y in zip_longest(a,b,fillvalue=0))

def mul(a, b):
    assert len(a)+len(b)-1 <= MAX_SLOTS
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return trim(c)

def at(a, x):
    result = 0
    for z in reversed(a):
        result = result*x+z
    return result

def signed_scalar_omitted_three(cols):
    a,b,c = cols
    return -(a[0]*(b[1]*c[2]-b[2]*c[1])
             -b[0]*(a[1]*c[2]-a[2]*c[1])
             +c[0]*(a[1]*b[2]-a[2]*b[1]))

raw_signed = [0]
for perm in permutations(range(3)):
    inversions = sum(perm[i] > perm[j] for i in range(3) for j in range(i+1, 3))
    term = mul(mul(columns[0][perm[0]], columns[1][perm[1]]), columns[2][perm[2]])
    raw_signed = plus(raw_signed, term, 1 if inversions % 2 else -1)
assert len(raw_signed) <= MAX_SLOTS
# Independently recompute the scalar cofactor via a Laplace expansion.
# These 23 distinct integer samples span the degree bound, even before reduction.
samples = range(-11, 12)
for x in samples:
    cols = [[at(xs, x) for xs in col] for col in columns]
    assert at(raw_signed, x) == signed_scalar_omitted_three(cols), x

raw_small = trim(z % P for z in raw_signed)
w = raw_small.copy()
quo = [0]*max(1, len(w)-3)
for k in range(len(w)-1, 2, -1):
    z = w[k] % P
    quo[k-3] = z
    for j in range(4):
        w[k-3+j] -= z*c[j]
    assert w[k] % P == 0
quo = trim(quo)
rem = [z % P for z in w[:3]]
assert rem == EXPECTED
diff = plus(raw_small, plus(rem, mul(c,quo)), -1)
assert all(z % P == 0 for z in diff)
carry = trim(z//P for z in diff)
assert all(len(z) <= MAX_SLOTS for z in (raw_small, quo, carry))
assert plus(plus(rem, mul(c,quo)), [P*z for z in carry]) == raw_small
budget = sum(map(abs,raw_small))+sum(map(abs,rem))+sum(map(abs,c))*sum(map(abs,quo))+P*sum(map(abs,carry))
assert budget < BASE//2
for x in samples:
    assert at(raw_small,x) == at(rem,x) + at(c,x)*at(quo,x) + P*at(carry,x)
    assert (at(raw_signed,x)-at(raw_small,x)) % P == 0

lean = r'''module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0FourthCofactorRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0R2ResidueUnit

@[expose] public section

/-! One carry certificate for the signed fourth cofactor in the
actual oriented center-zero cubic. No other scalar is computed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0R3
open NormalizedTable
open VerticalCenter0Model (centerZeroCubic)
open VerticalCenter0Sparse (actual_center_zero_fourth_residue rawCenter0FourthResidue)
open VerticalCenter0R2 (orientedMonic oriented_center_zero_monic_root)
open VerticalCenter2Coefficients (prime_int_zero)
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing IntegerPolyRootReplay.QuadraticAffine

variable {R : Type*} [CommRing R]

def expectedR3 : ZP := @REM@
private def quotientR3 : ZP := @QUO@
private def carryR3 : ZP := @CARRY@

private def r3RemainderExpr : Expr :=
  .plus (.atom expectedR3) (.plus (.times (.atom orientedMonic) (.atom quotientR3))
    (.coeff 1031 (.atom carryR3)))

private theorem r3_read_check :
    equalCheck @BASE@ (.atom rawCenter0FourthResidue) r3RemainderExpr=true := by decide

theorem actual_center_zero_r3_mod_cubic (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0) :
    archiveRawNormalizedR x (559:R) 0 3=eval expectedR3 x := by
  have cubic:=oriented_center_zero_monic_root f x root
  rw [actual_center_zero_fourth_residue f x]
  simpa only [r3RemainderExpr,Packing.read,cubic,prime_int_zero f,zero_mul,add_zero] using
    eq_of_packed x r3_read_check

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0R3
'''
for key,x in (("@REM@",rem),("@QUO@",quo),("@CARRY@",carry),("@BASE@",BASE)):
    lean = lean.replace(key,str(x))
assert "@REM@" not in lean and "@BASE@" not in lean
leaf = lean.encode("utf-8")
record = {
    "scope": "R3 only; no S, moments, terminal, row, or independent cofactor.",
    "prime": P,
    "base": BASE,
    "source_pins": PINS,
    "previous_pure_stdout_sha256": PREVIOUS_PURE_OUTPUT,
    "input_slot_lengths": [[len(z) for z in col] for col in columns],
    "samples": list(samples),
    "slots": [len(raw_small),len(c),len(quo),len(carry)],
    "raw_degree_bound": MAX_SLOTS-1,
    "l1_bound": budget,
    "oriented_cubic": c,
    "raw_signed_reduced": raw_small,
    "remainder": rem,
    "quotient": quo,
    "carry": carry,
    "lean_file": SOURCE_OUT,
    "lean_sha256": sha256(leaf).hexdigest(),
}
receipt = (json.dumps(record, sort_keys=True, indent=2)+"\n").encode("utf-8")
out.mkdir()
with (out/SOURCE_OUT).open("xb") as f:
    f.write(leaf)
with (out/"receipt.json").open("xb") as f:
    f.write(receipt)
print(json.dumps({"receipt_sha256":sha256(receipt).hexdigest(),"lean_sha256":record["lean_sha256"],
                  "slots":record["slots"],"remainder":rem,"samples":len(list(samples))},sort_keys=True))
