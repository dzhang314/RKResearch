module

import RKCert.ReviewedNative.SDIRKPaidRingLeading
import Mathlib.Data.ZMod.Basic

open RKResearch.Certified.SDIRKRetainedDecoder

#check @exists_paidExactDiagonalOneLeading
#print axioms exists_paidExactDiagonalOneLeading

/-- Genuine retained-block plus all-fresh terminal order over a paid
ring with nonzero nilpotent next-bush size 13. -/
example :
    ∃ s : ℕ, Nonempty (ExactTableau (ZMod 169) 12 s) ∧ 8*s ≤ 12*12 + 12*(8*Nat.sqrt (4*(12/2))+100) := by
  let _ : Fact (1 < 169) := ⟨by decide⟩
  have paid : IsUnit (Nat.factorial 12 : ZMod 169) :=
    IsUnit.of_mul_eq_one 168 (by decide)
  exact exists_paidExactDiagonalOneLeading (p:=12) (by decide) paid

example : (13 : ZMod 169) ≠ 0 ∧ (13 : ZMod 169)^2 = 0 := by decide
