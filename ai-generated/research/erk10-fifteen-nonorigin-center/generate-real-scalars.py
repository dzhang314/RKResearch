#!/usr/bin/env python3
"""Generate coefficient lists for the portable ERK10 real-embedding receipts."""
from fractions import Fraction as Q
from pathlib import Path
import json
import runpy
import sys

here = Path(__file__).resolve().parent
proof = runpy.run_path(str(here / "verify-real-embeddings.py"))
root = Path(sys.argv[1]) if len(sys.argv) == 3 else here.parent
out = Path(sys.argv[2]) if len(sys.argv) == 3 else Path(sys.argv[1])
def rat(x):
    q = Q(x)
    return f"({q.numerator} / {q.denominator})" if q.denominator != 1 else f"({q.numerator})"
def seq(xs, fn=rat):
    return "[" + ", ".join(map(fn, xs)) + "]"

data = []
for i, (name, filename, ns, _, c11) in enumerate(proof["FIELDS"]):
    j = json.loads((root / filename).read_text())
    r = j["relations"]
    f = "⟨" + ",\n  ".join((seq(ns, str), seq(r["R"]), seq(r["g"][0]), seq(r["g"][1]),
        seq(r["a"][0][0]), seq(r["a"][1][0]), "[true, true, false]" if i == 2 else "[true, true, true]")) + "⟩"
    data.append((f"provider{i}", f))
    if i == 2:
        constants = []
        for c in j["clocks"]:
            if all(Q(c[k][l][m]) == 0 for k in range(2) for l in range(2) for m in range(3) if k+l+m):
                constants.append(c[0][0][0])

header = """module

public import Init

@[expose] public section

namespace RKCert.ERK10RealEmbeddingScalars

set_option maxRecDepth 10000
set_option maxHeartbeats 0

abbrev Interval := Rat × Rat

def point (t : Rat) : Interval := (t,t)
def plus (a b : Interval) : Interval := (a.1+b.1,a.2+b.2)
def times (a b : Interval) : Interval :=
  let ac := a.1*b.1
  let ad := a.1*b.2
  let bc := a.2*b.1
  let bd := a.2*b.2
  (min (min ac ad) (min bc bd), max (max ac ad) (max bc bd))

def evalPoly (xs : List Rat) (x : Interval) : Interval :=
  xs.foldr (fun c y => plus (point c) (times x y)) (point 0)

def box (n : Int) : Interval :=
  ((n : Rat)/100000000000, ((n+1 : Int) : Rat)/100000000000)

def disc (linear constant : Interval) : Interval :=
  plus (times linear linear) (times (point (-4)) constant)

def sign (positive : Bool) (i : Interval) : Bool :=
  if positive then decide (i.1 > 0) else decide (i.2 < 0)

structure Provider where
  ns : List Int
  cubic : List Rat
  quadratic0 : List Rat
  quadratic1 : List Rat
  head0 : List Rat
  head1 : List Rat
  quadraticPositive : List Bool
"""
footer = """
def checkBox (p : Provider) (n : Int) (s : Bool) : Bool :=
  let x := box n
  let lo := (evalPoly p.cubic (point x.1)).1
  let hi := (evalPoly p.cubic (point x.2)).1
  decide (lo*hi < 0) &&
  sign s (disc (evalPoly p.quadratic1 x) (evalPoly p.quadratic0 x)) &&
  sign true (disc (evalPoly p.head1 x) (evalPoly p.head0 x))

def checkProvider (p : Provider) : Bool :=
  (List.zip p.ns p.quadraticPositive).all (fun (n, s) => checkBox p n s)

theorem originalQ3ControlledSigns : checkProvider provider0 = true := by decide +kernel
theorem q2ControlledSigns : checkProvider provider1 = true := by decide +kernel
theorem centerControlledSigns : checkProvider provider2 = true := by decide +kernel

-- For two real roots these tests say 0 < sum < 2, product > 0,
-- and that the quadratic has positive value at one.
def intervalRootGate (linear constant : Interval) : Bool :=
  decide (linear.1 > -2) && decide (linear.2 < 0) &&
  decide (constant.1 > 0) && decide (1 + linear.1 + constant.1 > 0)

theorem centerQuadraticInStepReceipts :
    (let p := provider2
     let x := box 6098473268
     intervalRootGate (evalPoly p.quadratic1 x) (evalPoly p.quadratic0 x) &&
     intervalRootGate (evalPoly p.head1 x) (evalPoly p.head0 x)) = true := by decide +kernel

theorem centerFixedClockReceipts :
    (centerFixedClocks.length == 11 &&
      centerFixedClocks.all (fun x => decide (0 ≤ x ∧ x ≤ 1))) = true := by decide +kernel

end RKCert.ERK10RealEmbeddingScalars

#print axioms RKCert.ERK10RealEmbeddingScalars.originalQ3ControlledSigns
#print axioms RKCert.ERK10RealEmbeddingScalars.q2ControlledSigns
#print axioms RKCert.ERK10RealEmbeddingScalars.centerControlledSigns
#print axioms RKCert.ERK10RealEmbeddingScalars.centerQuadraticInStepReceipts
#print axioms RKCert.ERK10RealEmbeddingScalars.centerFixedClockReceipts
"""
text = header + "\n" + "\n\n".join(f"def {name} : Provider :=\n  {datum}" for name, datum in data)
text += "\n\ndef centerFixedClocks : List Rat :=\n  " + seq(constants) + "\n" + footer
out.write_text(text)
