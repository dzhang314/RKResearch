module

public import ERK12WidthEighteenMinimumNonalignedTight
public import RKCert.ReviewedNative.ERKOrderTwelveEndpoint
public import RKCert.ReviewedNative.ERKFiniteTreeRankCompression
public import RKCert.ReviewedNative.ForwardNodalGain

@[expose] public section

/-! # Two additional actual late ranks at width eighteen

Ordinary order twelve and the field stage floor make the full paid tree
space observable. Nonalignment additionally gives a rank-one grade-ten
annihilator, even without clock escape at the last step.
-/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module
open scoped Matrix

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- A hypothetical minimum-width original tableau cannot have a
proper span of actual paid numerical columns through size twelve. -/
theorem actual_width_eighteen_tree_eleven_top
    (strict : ∀ i j, i ≤ j → A i j = 0)
    (ho : HasOrder 12 A b) : treeSpace A 11 = ⊤ := by
  have upper : WidthTreeRank A 11 ≤ 18 := by
    have m := Submodule.finrank_mono (show treeSpace A 11 ≤ ⊤ from le_top)
    simpa only [finrank_top,Module.finrank_fin_fun] using m
  have lower : 18 ≤ WidthTreeRank A 11 := by
    by_contra! few
    obtain ⟨T,w,strong,paid⟩ :=
      finite_tree_rank_delete (n:=17) (p:=12) strict ho (by exact few)
    exact (by decide : ¬ 18 ≤ 17) (paid.erk_order_twelve_stages_field strong)
  apply Submodule.eq_of_le_of_finrank_le le_top
  simpa only [finrank_top,Module.finrank_fin_fun] using lower

/-- At the minimal pure ranks the entire original sixth pure space is
not clock invariant. This is separate from stability of its raw mask. -/
theorem actual_minimum_F6_clock_escape
    (strict : ∀ i j, i ≤ j → A i j = 0)
    (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6 = 6) :
    ¬ (zeroSpace A 6).map (diag (nodes A)) ≤ zeroSpace A 6 := by
  intro invariant
  have sep := PolySeparated.of_coeff (explicit_coeff_separated strict ho (q:=6) (by decide))
  have gain := clock_invariant_incoming (j:=5) strict sep invariant
  change WidthPureRank A 5 + 3 ≤ WidthPureRank A 6 at gain
  have f5 := actual_width18_quintic_pure_rank_five strict ho
  omega

/-- Nonalignment forces the exact grade-ten numerical rank and its
one-dimensional original annihilator. No grade-nine clock-escape or
visibility premise is imposed. -/
theorem actual_minimum_nonaligned_tree_ten
    (strict : ∀ i j, i ≤ j → A i j = 0)
    (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6 = 6)
    (nonaligned : firstSeed A b ≠ 0) :
    WidthTreeRank A 10 = 17 ∧ back A b 0 = annih (treeSpace A 10) := by
  have T := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
  have nine := T.rankNine
  have first := first_dim_one nonaligned
  have upper := backward_count strict ho 10 0 (by decide)
  rw [first,Nat.add_zero] at upper
  have strictGrow : treeSpace A 9 < treeSpace A 10 := by
    refine lt_of_le_of_ne (treeSpace_mono A (by decide)) ?_
    intro flat
    have advance : treeSpace A 9 ≤ (treeSpace A 9).comap (mat A) := by
      have h := mat_treeSpace A 9
      change treeSpace A 9 ≤ (treeSpace A 10).comap (mat A) at h
      rwa [←flat] at h
    have mark : treeSpace A 9 ≤
        (treeSpace A 9).comap (diag (reflectedClock A)) := by
      have h := reflectedClock_treeSpace A 9
      change treeSpace A 9 ≤ (treeSpace A 10).comap (diag (reflectedClock A)) at h
      rwa [←flat] at h
    have a : (back A b 1).map (mat A.transpose) ≤ back A b 1 := by
      rw [T.backOne]
      exact annih_map_transpose advance
    have c : (back A b 1).map (diag (reflectedClock A)) ≤ back A b 1 := by
      rw [T.backOne]
      exact annih_map_diag mark
    have hcredit : pairCredit A b 1 ≤ back A b 1 :=
      adjointFlag_credit (pairCredit A b) 0
    have hcap : back A b 2 ≤ back A b 1 := by
      change back A b 1 ⊔ (back A b 1).map (mat A.transpose) ⊔
        (back A b 1).map (diag (reflectedClock A)) ⊔ pairCredit A b 1 ≤ back A b 1
      exact sup_le (sup_le (sup_le le_rfl a) c) hcredit
    have hlow := back_finrank strict ho 2 (by decide)
    rw [first] at hlow
    have mono := Submodule.finrank_mono hcap
    have cnt := finrank_annih (treeSpace A 9)
    rw [Fintype.card_fin, ←T.backOne] at cnt
    change WidthTreeRank A 9 + finrank K (back A b 1) = 18 at cnt
    omega
  have gain := Submodule.finrank_lt_finrank_of_lt strictGrow
  change WidthTreeRank A 9 < WidthTreeRank A 10 at gain
  change WidthTreeRank A 10 + 1 ≤ 18 at upper
  have dim : WidthTreeRank A 10 = 17 := by omega
  refine ⟨dim,Submodule.eq_of_le_of_finrank_le (back_annih ho 10 0 (by decide)) ?_⟩
  have cnt := finrank_annih (treeSpace A 10)
  rw [Fintype.card_fin] at cnt
  change WidthTreeRank A 10 + finrank K (annih (treeSpace A 10)) = 18 at cnt
  rw [first]
  omega

#print axioms actual_width_eighteen_tree_eleven_top
#print axioms actual_minimum_F6_clock_escape
#print axioms actual_minimum_nonaligned_tree_ten

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
