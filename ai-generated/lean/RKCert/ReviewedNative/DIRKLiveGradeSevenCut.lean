module

public import RKCert.ReviewedNative.ReflectedWordFlagExact
public import RKCert.ReviewedNative.Chronological.DIRKWordEarlyCount

import RKCert.ReviewedNative.Chronological.WordRankStep
import RKCert.ReviewedNative.DIRKOrderSix
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The live width-twenty cut at grade seven

One original order-fourteen cut fixes the two sixth ranks and their
weighted equality. No condition on a fifth rank or on reflected order
is used.
-/

namespace RKResearch.Certified.Graded
open RKResearch Reverse Module
open scoped Matrix

/-- Word pures are genuine rooted pures, with no order assumption. -/
theorem acWordZeroSpace_le_rooted {ι R : Type*} [Fintype ι] [CommRing R]
    (A : Matrix ι ι R) (j : ℕ) : acWordZeroSpace A j ≤ zeroSpace A j := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,u,_,_,e,paid,rfl⟩
  exact normDiff_mem A t u e paid

/-- Words are genuine rooted columns, with no order assumption. -/
theorem acWordSpace_le_rooted {ι R : Type*} [Fintype ι] [CommRing R]
    (A : Matrix ι ι R) (j : ℕ) : acWordSpace A j ≤ treeSpace A j := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,_,paid,rfl⟩
  exact Φ_mem_treeSpace A t paid

variable {K : Type*} [Field K] {A : Matrix (Fin 20) (Fin 20) K} {b : Fin 20 → K}

/-- The paid original midpoint and its genuine sixth seam, before any
fifth-rank calculation. `frontPureSeven` refers to the rooted space. -/
structure WidthTwentyDirkLiveCut (A : Matrix (Fin 20) (Fin 20) K) (b : Fin 20 → K) : Prop where
  frontSecond : finrank K (acWordZeroSpace A 2) = 0
  rearSecond : finrank K (primitiveBack A b 1) = 0
  wordSeven : finrank K (acWordSpace A 7) = 15
  frontSix : finrank K (acWordZeroSpace A 6) = 5
  rearSix : finrank K (primitiveBack A b 5) = 5
  rootedSix : finrank K (zeroSpace A 6) = 5
  frontPureSeven : finrank K (zeroSpace A 7) = 7
  sixthAgreement : zeroSpace A 6 = acWordZeroSpace (normalizedReflection A b) 6

/-- All weights are individually nonzero, so the original weighted
sixth embeds into its paid seventh annihilator. Initially only seven
ordinary polynomial columns are needed: their count already forces a
zero first row, which then earns the eighth column. -/
theorem widthTwenty_dirkLiveCut (ho : HasOrder 14 A b) (tri : A.IsLowerTriangular)
    (live : ∀ i, b i ≠ 0) : WidthTwentyDirkLiveCut A b := by
  have hw : HasACWordOrder 14 A b := fun t _ => ho t
  obtain ⟨stepF,stepR⟩ := hw.two_sided_rank_step (e:=0) (k:=1) (d:=2) (n:=1)
    (by decide) (fun _ _ lt => tri lt) (by decide) (by decide) (by decide)
    (by decide) (Or.inl (by decide))
  obtain ⟨⟨gainF,gainG⟩,⟨gainR,_⟩⟩ :=
    Chronological.dirk_word_grade_three_to_six_and_seven_gains tri hw (by decide)
  change finrank K (acWordZeroSpace A 2)+1 ≤ finrank K (acWordZeroSpace A 3) at stepF
  change finrank K (primitiveBack A b 1)+1 ≤ finrank K (primitiveBack A b 2) at stepR
  change finrank K (acWordZeroSpace A 3)+4 ≤ finrank K (acWordZeroSpace A 6) at gainF
  change finrank K (acWordZeroSpace A 3)+6 ≤ finrank K (acWordZeroSpace A 7) at gainG
  change finrank K (primitiveBack A b 2)+4 ≤ finrank K (primitiveBack A b 5) at gainR
  have room : finrank K (treeSpace A 7)+finrank K (annih (treeSpace A 7)) = 20 := by
    simpa only [Fintype.card_fin] using finrank_annih (treeSpace A 7)
  have emb : Function.Injective (diag b) := by
    intro u v eq
    funext i
    exact mul_left_cancel₀ (live i) (congrFun eq i)
  have capF : finrank K (zeroSpace A 6) ≤ finrank K (annih (treeSpace A 7)) := by
    rw [(Submodule.equivMapOfInjective (diag b) emb (zeroSpace A 6)).finrank_eq]
    exact Submodule.finrank_mono (map_zeroSpace_le_annih_treeSpace (j:=6) (k:=7) ho (by decide))
  have capR : finrank K (primitiveBack A b 5) ≤ finrank K (annih (treeSpace A 7)) :=
    Submodule.finrank_mono (primitiveBack_annih ho 7 5 (by decide))
  have lessSix : finrank K (acWordZeroSpace A 6) ≤ finrank K (zeroSpace A 6) :=
    Submodule.finrank_mono (acWordZeroSpace_le_rooted A 6)
  have lessSeven : finrank K (acWordSpace A 7) ≤ finrank K (treeSpace A 7) :=
    Submodule.finrank_mono (acWordSpace_le_rooted A 7)
  have low : 7 + finrank K (acWordZeroSpace A 7) ≤ finrank K (acWordSpace A 7) := by
    rw [←finrank_range_sup_eq_of_separation (coeffEval A 6) (acWordZeroSpace A 7)
      (coeff_separated_acWord_paid hw (q:=6) (j:=7) (by decide) (by decide))]
    exact Submodule.finrank_mono (acWordMidpoint_le_wordSpace A (q:=6) (j:=7) (by decide))
  have f2 : finrank K (acWordZeroSpace A 2) = 0 := by omega
  have first : ∀ i, A 0 i = 0 := by
    have e := monomialStageDefect_mem_acWordZeroSpace A 1
    rw [Submodule.finrank_eq_zero.mp f2, Submodule.mem_bot] at e
    exact dirk_first_row_of_zero_quadratic tri (congrFun e 0)
  have full : 8 + finrank K (acWordZeroSpace A 7) ≤ finrank K (acWordSpace A 7) := by
    rw [←finrank_range_sup_eq_of_separation (coeffEval A 7) (acWordZeroSpace A 7)
      (coeff_separated_acWord_zero_row hw first (d:=7) (j:=7) (by decide) (by decide))]
    exact Submodule.finrank_mono (acWordMidpoint_le_wordSpace A (q:=7) (j:=7) le_rfl)
  have w7 : finrank K (acWordSpace A 7) = 15 := by omega
  have rt7 : finrank K (treeSpace A 7) = 15 := by omega
  have r2 : finrank K (primitiveBack A b 1) = 0 := by omega
  have wf6 : finrank K (acWordZeroSpace A 6) = 5 := by omega
  have r6 : finrank K (primitiveBack A b 5) = 5 := by omega
  have rf6 : finrank K (zeroSpace A 6) = 5 := by omega
  have rootedSeven := treeSpace_rank_eq_of_separation (q:=7) ho (by decide)
    (coeff_defect_separated_zero_row ho first (by decide) (by decide))
  have pf7 : finrank K (zeroSpace A 7) = 7 := by omega
  refine ⟨f2,r2,w7,wf6,r6,rf6,pf7,?_⟩
  exact zeroSpace_eq_normalizedReflection_acWordZeroSpace_of_cut ho live
    (dirk_primitiveBack_one_zero r2).1 (j:=6) (k:=7)
    (by decide) (by change 20 ≤ _ + finrank K (primitiveBack A b 5); omega)
    (by change finrank K (primitiveBack A b 5) ≤ _; omega)

end RKResearch.Certified.Graded
