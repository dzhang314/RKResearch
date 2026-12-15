module

public import RKCert.ReviewedNative.Chronological.DIRKReflectedSixBank
public import RKCert.ReviewedNative.Chronological.DIRKWordSevenBank
public import RKCert.ReviewedNative.Chronological.WordRankBudget

import RKCert.ReviewedNative.Chronological.WordRankStep
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded.Chronological

open RKResearch Reverse Module

variable {K : Type*} [Field K] {s p : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}

theorem dirk_word_grade_five_to_seven_gain
    (ha : A.IsLowerTriangular) (ho : HasACWordOrder p A b) (hp : 12 ≤ p) :
    finrank K (acWordZeroSpace A 5)+3 ≤ finrank K (acWordZeroSpace A 7) ∧
    finrank K (primitiveBack A b 4)+3 ≤ finrank K (primitiveBack A b 6) := by
  have tri : ∀ i j : Fin (s+1), i.val < j.val+0 → A i j = 0 := fun i j q => ha q
  obtain ⟨f₅,r₅⟩ := ho.two_sided_rank_step (e:=0) (k:=1) (d:=2) (n:=4)
    (by decide) tri (by decide) (by decide) (by omega) (by omega) (Or.inl (by decide))
  obtain ⟨f₆,r₆⟩ := ho.two_sided_rank_step (e:=0) (k:=1) (d:=2) (n:=5)
    (by decide) tri (by decide) (by decide) (by omega) (by omega) (Or.inl (by decide))
  simp only [Nat.reduceAdd] at f₅ r₅ f₆ r₆
  constructor
  · by_cases cap : finrank K (acWordZeroSpace A 7) ≤ finrank K (acWordZeroSpace A 6)+1
    · have gain := forward_word_grade_six_adjacent_gain_of_small_exit ha ho hp cap
      omega
    · omega
  · by_cases cap : finrank K (primitiveBack A b 6) ≤ finrank K (primitiveBack A b 5)+1
    · have gain := reflected_word_grade_six_adjacent_gain_of_small_exit ha ho hp cap
      omega
    · omega

/-- Full native cumulative word-rank count; both early blocks and
every later scheduled double gain are proved on the actual tableau. -/
theorem dirk_two_sided_stages_field_with_native_early_gains
    (ha : A.IsLowerTriangular) (ho : HasACWordOrder p A b) (hp : 14 ≤ p) (m : ℕ) :
    (p+1)/2+1+dirkCumulativeWordCharge m (p/2)+dirkCumulativeWordCharge m ((p-1)/2) ≤ s+1 := by
  obtain ⟨front,back⟩ := dirk_word_grade_five_to_seven_gain ha ho (by omega)
  refine ho.dirk_two_sided_stages_field_of_cumulative_gain ha hp m ⟨front,fun _ => back⟩ ?_
  intro n atLeast _ cut
  exact word_rank_double_gain_of_seven_inputs ha ho atLeast (by omega)

/-- Residue-field descent makes the unconditioned cumulative word
count uniform over every nonzero commutative coefficient ring. -/
theorem dirk_two_sided_stages_with_native_early_gains
    {R : Type*} [CommRing R] [Nontrivial R] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (ha : A.IsLowerTriangular) (ho : HasACWordOrder p A b) (hp : 14 ≤ p) (m : ℕ) :
    (p+1)/2+1+dirkCumulativeWordCharge m (p/2)+dirkCumulativeWordCharge m ((p-1)/2) ≤ s := by
  cases s with
  | zero =>
    have q := ho.hasQuadratureOrder 0 (by omega)
    simp [dotProduct] at q
  | succ s =>
    obtain ⟨I,hI⟩ := Ideal.exists_maximal R
    let _ := hI
    let _ := Ideal.Quotient.field I
    let f := Ideal.Quotient.mk I
    have tri : (A.map f).IsLowerTriangular := by
      intro i j lt
      change f (A i j) = 0
      rw [ha lt,map_zero]
    exact dirk_two_sided_stages_field_with_native_early_gains tri (ho.map f) hp m

end RKResearch.Certified.Graded.Chronological
