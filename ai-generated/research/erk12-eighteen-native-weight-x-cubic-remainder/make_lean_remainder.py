"""Separate exact division / residual identities, avoiding a general solver."""
from pathlib import Path
import argparse
import sympy as s

from generate import x, X, J5, J6, j5, j6, eval_coeffs
from make_lean_scalar import HEAD, TAIL, defpoly


def divided():
    num = j5 * J6 - j6 * J5
    M, no = s.div(num, X-x, X)
    assert no == 0
    p = s.Poly(M, X)
    src = HEAD.format(imports="""public import ERK12WeightXCubicScalarData
import Mathlib.Tactic.Ring""", opening="")
    src += "variable {R : Type*} [CommRing R]\n\n"
    src += "".join(defpoly(f"mC{i}", eval_coeffs(p.nth(i))) for i in range(6))
    return src + """
def wxDifference (x z : R) : R :=
  mC0 x+mC1 x*z+mC2 x*z^2+mC3 x*z^3+mC4 x*z^4+mC5 x*z^5

/-- Check the literal numerator without a division or leading guard. -/
theorem weight_x_divided_difference (x z : R) :
    (z-x)*wxDifference x z=j5 x*j6 z-j6 x*j5 z := by
  simp only [wxDifference,mC0,mC1,mC2,mC3,mC4,mC5,j5,j6]
  ring

#print axioms weight_x_divided_difference
""" + TAIL


def residual():
    src = HEAD.format(imports="""public import ERK12WeightXCubicDividedDiff
import Mathlib.Tactic.Ring""", opening="")
    return src + """
variable {K : Type*} [Field K] [CharZero K]

def cubV (x u : K) : K := -(6/5:K)*x*(u+x)
def cubW (x u : K) : K := (3/10:K)*x^2*u+(2/5:K)*x^3
def cubShape (x u z : K) : K := z^3+u*z^2+cubV x u*z+cubW x u

def multi2 (x : K) : K := mC5 x
def multi1 (x u : K) : K := mC4 x-u*multi2 x
def multi0 (x u : K) : K := mC3 x-u*multi1 x u-cubV x u*multi2 x

private theorem rem_two (x u : K) :
   mC2 x=u*multi0 x u+cubV x u*multi1 x u+cubW x u*multi2 x+(78/5:K)*e0 x u := by
  simp only [multi0,multi1,multi2,cubV,cubW,mC2,mC3,mC4,mC5,e0,e0C0,e0C1,e0C2,e0C3]
  ring

private theorem rem_one (x u : K) :
   mC1 x=cubV x u*multi0 x u+cubW x u*multi1 x u+(13/25:K)*e1 x u := by
  simp only [multi0,multi1,multi2,cubV,cubW,mC1,mC3,mC4,mC5,e1,e1C0,e1C1,e1C2,e1C3]
  ring

private theorem rem_zero (x u : K) :
   mC0 x=cubW x u*multi0 x u+(13/25:K)*e2 x u := by
  simp only [multi0,multi1,multi2,cubV,cubW,mC0,mC3,mC4,mC5,e2,e2C0,e2C1,e2C2,e2C3]
  ring

/-- Whole actual evaluated remainder, with independently small
coefficient checks. The three positive rational scales are exact. -/
theorem weight_x_cubic_evaluated_residual (x u z : K) :
    wxDifference x z =
      cubShape x u z*(multi0 x u+multi1 x u*z+multi2 x*z^2)+
      (78/5:K)*e0 x u*z^2+(13/25:K)*e1 x u*z+(13/25:K)*e2 x u := by
  rw [wxDifference,rem_zero x u,rem_one x u,rem_two x u,cubShape]
  simp only [multi0,multi1,multi2]
  ring

#print axioms weight_x_cubic_evaluated_residual
""" + TAIL


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--out", type=Path, required=True)
    ns = ap.parse_args()
    for name, doc in (("ERK12WeightXCubicDividedDiff.lean", divided()),
                      ("ERK12WeightXCubicRemainder.lean", residual())):
        path = ns.out / name
        if ns.check:
            assert path.read_text() == doc, name
        else:
            path.write_text(doc)
    print("Generated denominator-free divided difference and checked-coefficient residual sources.")
