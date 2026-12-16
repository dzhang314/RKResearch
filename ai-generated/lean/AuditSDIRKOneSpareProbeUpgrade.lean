module

import RKCert.ReviewedNative.SDIRKOneSpareProbeUpgrade
import Mathlib.Data.ZMod.Basic

open RKResearch RKResearch.Certified
open MatrixEvaluationRank PaidIntegerRankRepair PaidRingMomentDecoder
open SDIRKInterpolationLayer SDIRKRetainedDecoder
open scoped Matrix

#check @evalRow
#check @evalStack
#check @evalStack_map
#check @rank_evalStack_snoc_mono
#check @rank_evalStack_snoc_of_notMem
#check @rank_evalStack_empty
#check @span_evalRow_eq_top
#check @exists_evalRow_notMem
#check @independent_rows_of_rank_height
#check @mulVec_injective_of_rank_width
#check @exists_integer_evaluation_repair
#check @exists_evaluation_oneDefect_step
#check @exists_oneSpare_integer_evaluations
#check @exists_factorialLocalization_oneSpare_bank
#check @exists_paid_oneSpare_integer_bank
#check @exists_paid_oneSpare_integer_decoder_plan
#check @append_decoder_probe_receipt
#check @exists_oneSpare_probeUpgrade
#print axioms evalRow
#print axioms evalStack
#print axioms evalStack_map
#print axioms rank_evalStack_snoc_mono
#print axioms rank_evalStack_snoc_of_notMem
#print axioms rank_evalStack_empty
#print axioms span_evalRow_eq_top
#print axioms exists_evalRow_notMem
#print axioms independent_rows_of_rank_height
#print axioms mulVec_injective_of_rank_width
#print axioms exists_integer_evaluation_repair
#print axioms exists_evaluation_oneDefect_step
#print axioms exists_oneSpare_integer_evaluations
#print axioms exists_factorialLocalization_oneSpare_bank
#print axioms exists_paid_oneSpare_integer_bank
#print axioms exists_paid_oneSpare_integer_decoder_plan
#print axioms append_decoder_probe_receipt
#print axioms exists_oneSpare_probeUpgrade

/-- Two true one-spare upgrades from the actual order-eight tableau
over Z/121 use two plus four physical zero-output stages. Exact
order eight survives and the decoder reaches rooted grade six. -/
example : ∃ (A : Matrix (Fin 43) (Fin 43) (ZMod 121)) (b : Fin 43 → ZMod 121)
    (D : Matrix (Fin 6) (Fin 43) (ZMod 121)),
    A.IsLowerTriangular ∧ (∀ i, A i i=1) ∧
      HasOrder 8 A b ∧ ¬HasOrder 9 A b ∧ Decodes A D := by
  let _ : Fact (1 < 121) := ⟨by decide⟩
  have paid : IsUnit (Nat.factorial 8 : ZMod 121) :=
    IsUnit.of_mul_eq_one (9 : ZMod 121) (by decide)
  obtain ⟨A,b,lo,di,order,no9⟩ := exists_exactOrder (p:=8) (by decide) paid 1
  obtain ⟨D₀,decoded₀⟩ := exists_paid_hilbert_ringDecoder (q:=3) paid (by decide) order
  obtain ⟨U₁,closed₁,lo₁,di₁,order₁,_,D₁,decoded₁⟩ :=
    exists_oneSpare_probeUpgrade (p:=8) (q:=3) (r:=3) paid (by decide) (by decide)
      order D₀ decoded₀ 1 (fun _ _ h => lo _ _ h) di
  let B := appendRows A U₁ 1
  let v := padWeights 2 b
  obtain ⟨U₂,closed₂,lo₂,di₂,order₂,_,D₂,decoded₂⟩ :=
    exists_oneSpare_probeUpgrade (p:=8) (q:=4) (r:=2) paid (by decide) (by decide)
      order₁ D₁ decoded₁ 1 lo₁ di₁
  exact ⟨appendRows B U₂ 1, padWeights 4 v, D₂, lo₂, di₂, order₂,
    fun next => no9 ((closed₁.hasOrder_pad b 9).mp ((closed₂.hasOrder_pad v 9).mp next)), decoded₂⟩
