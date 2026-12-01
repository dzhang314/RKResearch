module
public import ERK12WidthEighteenMinimumNormalizedMixedIff
public import ERK12NativeAnchoredQuinticModelEquality

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ} {t : Fin 18}
variable {U : Submodule ℝ (Fin 18→ℝ)} {M : MinimumThreeUnitPlacedMasks A b t U}
variable {w : Fin 18→ℝ} {Q : ℝ[X]}

/-- An arbitrary paid anchored scalar input with the exact normalized
reads is realizable on its original strict prefix. Unbegun common
axes can take freely assigned scalar values. -/
theorem actual_minimum_realize_normalized_anchored_input (P : MinimumCommonNormalizedModel M w Q)
    (strict : ∀ i j,i≤j→A i j=0)
    (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    (w4 : w∈zeroSpace A 4)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (zeroLoud : ∀ i∈minimumEightPrefixRows M,nodes A i=0 → w i≠0)
    (qDegree : Q.natDegree≤2) {n : ℕ} (room : n≤12)
    (f N : ℝ[X]) (fD : f.natDegree≤5) (f0 : f.eval 0=0) (nD : N.natDegree+P.shared.card≤6)
    (zeros : ∀ a∈minimumLiteralResidualLabels M P.shared n,N.eval a=0)
    (fits : ∀ a∈P.grid,a∉P.shared \ minimumLiteralOpeningLabels M P.shared n →
      f.eval a=minimumCommonCalibratedWeight P a*N.eval a) :
    ∃ p : ℝ[X],p.degree < (2:WithBot ℕ) ∧
      ∀ a : ℝ,blockMatch (nodes A) (evalNodes A f+weightedEval (nodes A) w p) U a n := by
  have m0 (a : ℝ) (am : a∈P.grid) : a≠0 := ne_of_gt (P.interior a am).1
  have debt : P.q.natDegree+P.shared.card≤2 := P.totalDegree.trans_le qDegree
  obtain ⟨F,p,fd,pd,rep,read⟩ := common_normalized_numerator_surjective P.grid P.shared P.five
    P.sharedSubset (fun a aj=>m0 a (P.sharedSubset aj)) P.q P.qOutside
    (by decide : 1≤2) debt N nD f.eval
  have Fd : ((X:ℝ[X])*F).natDegree≤5 :=
    natDegree_mul_le_of_le (natDegree_X_le (R:=ℝ)) fd
  have F0 : ((X:ℝ[X])*F).eval 0=0 := by simp only [eval_mul,eval_X,zero_mul]
  have fRep : (X:ℝ[X])*F=f := by
    apply anchored_quintics_equal_of_five_model_reads P.grid P.five m0 Fd fD F0 f0
    intro a am
    by_cases aj : a∈P.shared
    · exact read a aj
    · have measured := fits a am (fun member=>aj (Finset.mem_sdiff.mp member).1)
      rw [minimum_common_ordinary_fixed_read_eq P am aj F p,measured]
      change minimumCommonCalibratedWeight P a*(minimumNormalizedNumerator P F p).eval a=
        minimumCommonCalibratedWeight P a*N.eval a
      rw [rep]
  have pD : p.degree < (2:WithBot ℕ) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (show p.natDegree < 2 by omega))
  refine ⟨p,pD,?_⟩
  rw [←fRep]
  apply (actual_minimum_normalized_mixed_iff P strict last prot w4 flags zeroLoud F p room).mpr
  change N=minimumNormalizedNumerator P F p at rep
  rw [←rep,fRep]
  exact ⟨zeros,fits⟩

#print axioms actual_minimum_realize_normalized_anchored_input

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
