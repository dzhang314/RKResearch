module

import RKCert.ReviewedNative.SDIRKTwoBankProbeUpgrade
import Mathlib.Data.ZMod.Basic

open RKResearch RKResearch.Certified.SDIRKInterpolationLayer
open RKResearch.Certified.SDIRKRetainedDecoder
open scoped Matrix

#check @pureAt_of_cleared_action
#check @pureAt_of_row_moments
#check @appendRows_chronological
#check @appendRows_pure_of_decoder
#check @appendRows_closedPrefix
#check @exists_paid_hilbert_ringDecoder
#check @exists_twoBank_probeUpgrade
#print axioms pureAt_of_cleared_action
#print axioms pureAt_of_row_moments
#print axioms appendRows_chronological
#print axioms appendRows_pure_of_decoder
#print axioms appendRows_closedPrefix
#print axioms exists_paid_hilbert_ringDecoder
#print axioms exists_twoBank_probeUpgrade

/-- An actual paid order-four tableau over Z/25 gains a three-grade
decoder from two appended, physically pure zero-output probes,
while keeping exact ordinary order four. -/
example :
    ∃ (A : Matrix (Fin 13) (Fin 13) (ZMod 25)) (b : Fin 13 → ZMod 25)
      (D : Matrix (Fin 3) (Fin 13) (ZMod 25)),
      A.IsLowerTriangular ∧ (∀ i, A i i = 1) ∧ HasOrder 4 A b ∧ ¬HasOrder 5 A b ∧ Decodes A D := by
  let _ : Fact (1 < 25) := ⟨by decide⟩
  have paid : IsUnit (Nat.factorial 4 : ZMod 25) :=
    IsUnit.of_mul_eq_one (24 : ZMod 25) (by decide)
  obtain ⟨A,b,lower,diag,order,exactOrder⟩ := exists_exactOrder (p:=4) (by decide) paid 1
  obtain ⟨D,decode⟩ := exists_paid_hilbert_ringDecoder (p:=4) (q:=1) paid (by decide) order
  obtain ⟨U,closed,lower',diag',order',_,D',decode'⟩ :=
    exists_twoBank_probeUpgrade (p:=4) (q:=1) (r:=1) paid (by decide) (by decide)
      order D decode 1 (fun _ _ h => lower _ _ h) diag
  exact ⟨appendRows A U 1, padWeights 2 b, D', lower', diag', order',
    fun order5 => exactOrder ((closed.hasOrder_pad b 5).mp order5), decode'⟩
