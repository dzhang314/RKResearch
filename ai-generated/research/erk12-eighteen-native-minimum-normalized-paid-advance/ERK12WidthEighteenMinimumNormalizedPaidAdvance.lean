module
public import ERK12WidthEighteenMinimumNormalizedMixedInput
public import ERK12NativeCommonPrimitiveNumeratorDegree
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ} {t : Fin 18}
variable {U : Submodule ℝ (Fin 18→ℝ)} {M : MinimumThreeUnitPlacedMasks A b t U}
variable {w : Fin 18→ℝ} {Q : ℝ[X]}

/-- Strict original one-row advance of the genuine normalized mixed
space. Its degree rises by one and only detected original residual
labels become roots. No projected order is used. -/
theorem actual_minimum_normalized_paid_advance (P : MinimumCommonNormalizedModel M w Q)
    (strict : ∀ i j,i≤j→A i j=0)
    (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    (Head : MinimumLiveHead A 2 U w) (w4 : w∈zeroSpace A 4)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (zeroLoud : ∀ i∈minimumEightPrefixRows M,nodes A i=0 → w i≠0)
    (qDegree : Q.natDegree≤2) {i o : Fin 18} (i12 : i.val≤12) (o12 : o.val≤12)
    (step : o.val ≤ i.val+1)
    (f N : ℝ[X]) (fD : f.natDegree≤5) (f0 : f.eval 0=0) (nD : N.natDegree+P.shared.card≤6)
    (zeros : ∀ a∈minimumLiteralResidualLabels M P.shared i.val,N.eval a=0)
    (fits : ∀ a∈P.grid,a∉P.shared \ minimumLiteralOpeningLabels M P.shared i.val →
      f.eval a=minimumCommonCalibratedWeight P a*N.eval a) :
    ∃ K : ℝ[X],K.natDegree+P.shared.card≤7 ∧
      (∀ a∈minimumLiteralResidualLabels M P.shared o.val,K.eval a=0) ∧
      ∀ a∈P.grid,a∉P.shared \ minimumLiteralOpeningLabels M P.shared o.val →
        (primitive f).eval a=minimumCommonCalibratedWeight P a*K.eval a := by
  obtain ⟨p,pD,mask⟩ := actual_minimum_realize_normalized_anchored_input P strict last prot w4 flags
    zeroLoud qDegree i12 f N fD f0 nD zeros fits
  obtain ⟨u,uU,R,Rd,track⟩ := actual_minimum_mixed_prefix_mask_payment strict step Head f p fD pD mask
  obtain ⟨G,Gd,sRep⟩ := primitive_factor_of_anchored_quintic f fD f0
  have rD : R.natDegree≤2 := by
    by_cases gone : R=0
    · simp [gone]
    · have rd := (natDegree_lt_iff_degree_lt gone).mpr Rd
      omega
  let K := minimumNormalizedNumerator P G (-R)
  have kD : K.natDegree+P.shared.card≤7 :=
    common_primitive_numerator_degree P.grid P.shared P.five P.sharedSubset P.q G R
      (P.totalDegree.trans_le qDegree) Gd rD
  have matchOutput (a : ℝ) :
      blockMatch (nodes A) (evalNodes A (X*G)+weightedEval (nodes A) w (-R)) U a o.val := by
    refine ⟨u,uU,fun j early _=>?_⟩
    have observed := track j (show j < o from early)
    simp only [Pi.add_apply,evalNodes_apply,weightedEval_apply,eval_neg,←sRep]
    linear_combination -observed
  obtain ⟨root,read⟩ := (actual_minimum_normalized_mixed_iff P strict last prot w4 flags
    zeroLoud G (-R) o12).mp matchOutput
  refine ⟨K,kD,root,fun a am notFree=>?_⟩
  rw [sRep]
  exact read a am notFree

#print axioms actual_minimum_normalized_paid_advance

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
