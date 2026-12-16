module

import RKCert.ReviewedNative.SDIRKTwoBankBlockPreparation
import Mathlib.Data.ZMod.Basic

open RKResearch RKResearch.Certified.SDIRKInterpolationLayer
open RKResearch.Certified.SDIRKRetainedDecoder
open scoped Matrix

#check @twoBankProbeWidth
#check @paid_twoBank_blockPreparation
#check @twoBank_scheduleWidth_le
#check @executePaidTwoBankSchedule
#check @executePaidTwoBankLeading
#print axioms twoBankProbeWidth
#print axioms paid_twoBank_blockPreparation
#print axioms twoBank_scheduleWidth_le
#print axioms executePaidTwoBankSchedule
#print axioms executePaidTwoBankLeading

/-- Both physical grade increments run on the actual order-eight
old tableau over Z/121. Its lifted bank is closed on the original
37-stage prefix, and the eight probes carry no old output. -/
example : ∃ (A : Matrix (Fin 45) (Fin 45) (ZMod 121)) (b : Fin 45 → ZMod 121)
    (D : Matrix (Fin 6) (Fin 45) (ZMod 121)),
    A.IsLowerTriangular ∧ (∀ i, A i i=1) ∧
      HasOrder 8 A b ∧ ¬HasOrder 9 A b ∧ Decodes A D := by
  let _ : Fact (1 < 121) := ⟨by decide⟩
  have paid : IsUnit (Nat.factorial 8 : ZMod 121) :=
    IsUnit.of_mul_eq_one (9 : ZMod 121) (by decide)
  obtain ⟨A,b,low,diag,order,no9⟩ := exists_exactOrder (p:=8) (by decide) paid 1
  let initial : ExactTableau (ZMod 121) (oldOrder 5 0 0) 37 :=
    ⟨A,b,fun _ _ h => low _ _ h,diag,order,no9⟩
  obtain ⟨B,closed,lo,di,D,decode⟩ :=
    paid_twoBank_blockPreparation (m:=5) (eps:=0) (B:=2) (by decide) (by decide) (by decide)
      paid initial
  exact ⟨B, padWeights 8 b, D, lo, di, (closed.hasOrder_pad b 8).mpr order,
    fun next => no9 ((closed.hasOrder_pad b 9).mp next), decode⟩
