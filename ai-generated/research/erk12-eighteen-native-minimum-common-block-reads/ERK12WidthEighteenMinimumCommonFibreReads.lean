module
public import ERK12WidthEighteenMinimumLiteralBlockMatch
public import ERK12WidthEighteenMinimumCommonFirstOpening
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- A common block is controlled by exactly its first physical raw
read and any subsequent living read. This is a characterization on
the actual pre-marker original prefix, not a claim about a cut of a
reduced quotient. -/
theorem actual_minimum_common_fibre_two_literal_reads
    (strict : ∀ i j,i≤j→A i j=0)
    {t : Fin 18} (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (M : MinimumThreeUnitPlacedMasks A b t U)
    {a : ℝ} (a0 : a≠0)
    {i : Fin 18} (iR : i∈minimumEightPrefixRows M) (ia : nodes A i=a)
    (first : ∀ j : Fin 18,j < i → ¬live U j → nodes A j≠a)
    (later : ∀ j∈minimumEightPrefixRows M,i < j → nodes A j=a → w j=0)
    (u v : ℝ) {n : ℕ} (room : n≤12) :
    blockMatch (nodes A) (u•(1:Fin 18→ℝ)+v•w) U a n ↔
      (i.val < n → u+v*w i=0) ∧
      (∀ j∈minimumEightPrefixRows M,j.val < n → i < j → nodes A j=a → u=0) := by
  have clause := actual_minimum_block_match_iff_exterior_zeros prot M
    (u•(1:Fin 18→ℝ)+v•w) a room
  rw [clause]
  have ext := (minimum_eight_prefix_rows_actual M).2
  constructor
  · intro paid
    refine ⟨fun early=>?_,fun j jR early ij own=>?_⟩
    · have e := paid i early (ext i iR).2.2 ia
      simpa only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] using e
    · have e := paid j early (ext j jR).2.2 own
      simpa only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,later j jR ij own,mul_zero,add_zero] using e
  · rintro ⟨openV,doneV⟩ j early outside own
    simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    rcases lt_trichotomy j i with before|same|after
    · exact (first j before outside own).elim
    · subst j
      exact openV early
    · have j0 : j≠0 := by
        intro zero
        rw [zero,minimum_strict_origin_clock_zero strict] at own
        exact a0 own.symm
      have jR := (minimum_eight_prefix_rows_iff last prot M j).mpr ⟨early.trans_le room,j0,outside⟩
      rw [later j jR after own,mul_zero,add_zero]
      exact doneV j jR early after own

#print axioms actual_minimum_common_fibre_two_literal_reads

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
