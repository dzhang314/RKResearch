module

import RKCert.ReviewedNative.SDIRKPaidRingOneSpareLeading
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

open RKResearch.Certified.SDIRKRetainedDecoder
open RKResearch.Certified.NatSqrtCharge

#check @DecoderProbeUpgrade
#check @paid_blockPreparation_of_upgrade
#check @paid_oneSpare_blockPreparation
#check @factorial_paid_of_le
#check @twice_affine_head_sum
#check @sqrtCharge
#check @sqrtCharge_mono
#check @sqrtCharge_slice_le
#check @three_mul_sqrtCharge_le
#check @oneSpareRefinedWidth
#check @exists_paidExactDiagonalOneOneSpareSum
#check @oneSpareRefinedWidth_bound
#check @exists_paidExactDiagonalOneOneSpare
#print axioms DecoderProbeUpgrade
#print axioms paid_blockPreparation_of_upgrade
#print axioms paid_oneSpare_blockPreparation
#print axioms factorial_paid_of_le
#print axioms twice_affine_head_sum
#print axioms sqrtCharge
#print axioms sqrtCharge_mono
#print axioms sqrtCharge_slice_le
#print axioms three_mul_sqrtCharge_le
#print axioms oneSpareRefinedWidth
#print axioms exists_paidExactDiagonalOneOneSpareSum
#print axioms oneSpareRefinedWidth_bound
#print axioms exists_paidExactDiagonalOneOneSpare

/-- An actual multiblock one-spare schedule followed by the all-fresh
terminal, over a paid ring with square-zero next-bush size 23. -/
example : ∃ s : ℕ, Nonempty (ExactTableau (ZMod 529) 22 s) ∧ s≤196 := by
  let _ : Fact (1 < 529) := ⟨by decide⟩
  have pay : IsUnit (Nat.factorial 22 : ZMod 529) :=
    IsUnit.of_mul_eq_one 344 (by decide)
  obtain ⟨s,good,budget⟩ :=
    exists_paidExactDiagonalOneOneSpareSum (N:=11) (eps:=0) (by decide) (by decide) pay
  have exactCost : oneSpareRefinedWidth 11 0=196 := by
    have n20 : Nat.sqrt 20 = 4 := (Nat.eq_sqrt.mpr (by decide)).symm
    have n24 : Nat.sqrt 24 = 4 := (Nat.eq_sqrt.mpr (by decide)).symm
    have n28 : Nat.sqrt 28 = 5 := (Nat.eq_sqrt.mpr (by decide)).symm
    have n32 : Nat.sqrt 32 = 5 := (Nat.eq_sqrt.mpr (by decide)).symm
    have n36 : Nat.sqrt 36 = 6 := (Nat.eq_sqrt.mpr (by decide)).symm
    have n40 : Nat.sqrt 40 = 6 := (Nat.eq_sqrt.mpr (by decide)).symm
    norm_num [oneSpareRefinedWidth, Finset.sum_range_succ, n20,n24,n28,n32,n36,n40]
  exact ⟨s,good,exactCost ▸ budget⟩

example : (23 : ZMod 529) ≠ 0 ∧ (23 : ZMod 529)^2 = 0 := by decide
