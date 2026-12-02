module

public import ERK12WidthEighteenNonalignedLateRanks
public import RKCert.ReviewedNative.NativeClockStaircase

@[expose] public section

/-! # True nonaligned numerical restrictions on a single clock fibre -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module

noncomputable section
variable {K : Type*} [Field K]

private theorem on_clock_fibre_of_sup {ι : Type*} {c : ι → K}
    {U : Submodule K (ι → K)} {v : ι → K} (hv : v ∈ U ⊔ U.map (diag c))
    (x : K) : ∃ u ∈ U, ∀ i, c i = x → u i = v i := by
  obtain ⟨u,hu,_,⟨w,hw,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
  refine ⟨u+x • w,U.add_mem hu (U.smul_mem _ hw),?_⟩
  intro i ci
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,diag_apply,ci]

variable [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- At minimum sextic rank the full pure quintic space gains exactly its
first clock mark. This does not assume invariance of the raw mask. -/
theorem actual_minimum_pure_six_clock_step
    (strict : ∀ i j, i ≤ j → A i j = 0)
    (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6 = 6) :
    zeroSpace A 6 = zeroSpace A 5 ⊔ (zeroSpace A 5).map (diag (nodes A)) := by
  have f5 := actual_width18_quintic_pure_rank_five strict ho
  apply zeroSpace_clock_step_of_unit (n:=5)
  · change WidthPureRank A 6 ≤ WidthPureRank A 5+1
    omega
  · intro invariant
    have sep := PolySeparated.of_coeff (explicit_coeff_separated strict ho (q:=5) (by decide))
    have gain := clock_invariant_outgoing (j:=5) strict sep le_rfl invariant
    change WidthPureRank A 5 + 3 ≤ WidthPureRank A 6 at gain
    omega

private theorem one_mem_tree (j : ℕ) : (1 : Fin 18 → K) ∈ treeSpace A j := by
  change Φ FiniteRootedTree.leaf A ∈ _
  exact Φ_mem_treeSpace _ _ (by simp [FiniteRootedTree.order])

/-- Every true size-seven numerical column on a single numerical
clock fibre can equally be read from the actual size-six space. -/
theorem actual_minimum_tree_six_fibre_lift
    (strict : ∀ i j, i ≤ j → A i j = 0)
    (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6 = 6)
    (x : K) {v : Fin 18 → K} (hv : v ∈ treeSpace A 6) :
    ∃ u ∈ treeSpace A 5, ∀ i, nodes A i = x → u i = v i := by
  rw [treeSpace_coeff_sup ho (q:=6) (by decide)] at hv
  obtain ⟨_,⟨a,rfl⟩,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
  rw [actual_minimum_pure_six_clock_step strict ho f6] at hw
  obtain ⟨u,hu,eq⟩ := on_clock_fibre_of_sup hw x
  let k : K := ∑ j : Fin 7, a j * x^j.val
  refine ⟨k • (1 : Fin 18 → K)+u,(treeSpace A 5).add_mem
      ((treeSpace A 5).smul_mem k (one_mem_tree 5)) (zeroSpace_le_treeSpace A 5 hu),?_⟩
  intro i hi
  have eval : coeffEval A 6 a i = k := by
    rw [coeffEval_apply,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.smul_apply,smul_eq_mul,normTree_clockTree,hi]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one,eval,eq i hi]

/-- The true size-ten numerical space has exactly the same reads on any
single clock fibre as the original size-six numerical space. -/
theorem actual_minimum_nonaligned_grade_nine_fibre_lift
    (strict : ∀ i j, i ≤ j → A i j = 0)
    (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6 = 6)
    (nonaligned : firstSeed A b ≠ 0) (x : K)
    {v : Fin 18 → K} (hv : v ∈ treeSpace A 9) :
    ∃ u ∈ treeSpace A 5, ∀ i, nodes A i = x → u i = v i := by
  have T := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
  rw [T.nine] at hv
  obtain ⟨w,hw,h9⟩ := on_clock_fibre_of_sup hv x
  rw [T.eight] at hw
  obtain ⟨y,hy,h8⟩ := on_clock_fibre_of_sup hw x
  rw [T.seven] at hy
  obtain ⟨z,hz,h7⟩ := on_clock_fibre_of_sup hy x
  obtain ⟨u,hu,h6⟩ := actual_minimum_tree_six_fibre_lift strict ho f6 x hz
  exact ⟨u,hu,fun i h => (h6 i h).trans ((h7 i h).trans ((h8 i h).trans (h9 i h)))⟩

/-- If the true rank-two adjoint room escapes the clock, the preceding
single-fibre numerical profile identity extends to grade ten. -/
theorem actual_minimum_nonaligned_grade_ten_fibre_lift
    (strict : ∀ i j, i ≤ j → A i j = 0)
    (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6 = 6)
    (nonaligned : firstSeed A b ≠ 0)
    (escape : ¬ (back A b 1).map (diag (reflectedClock A)) ≤ back A b 1)
    (x : K) {v : Fin 18 → K} (hv : v ∈ treeSpace A 10) :
    ∃ u ∈ treeSpace A 5, ∀ i, nodes A i = x → u i = v i := by
  have T := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
  have rank := (actual_minimum_nonaligned_tree_ten strict ho f6 nonaligned).1
  have cap : finrank K (treeSpace A (9+1)) ≤ finrank K (treeSpace A 9)+1 := by
    change WidthTreeRank A 10 ≤ WidthTreeRank A 9+1
    rw [rank,T.rankNine]
  obtain ⟨eq,_⟩ := actual_tree_clock_step_of_unit_cap cap (by rwa [←T.backOne])
  change treeSpace A 10 = _ at eq
  rw [eq] at hv
  obtain ⟨w,hw,h10⟩ := on_clock_fibre_of_sup hv x
  obtain ⟨u,hu,h9⟩ := actual_minimum_nonaligned_grade_nine_fibre_lift
    strict ho f6 nonaligned x hw
  exact ⟨u,hu,fun i h => (h9 i h).trans (h10 i h)⟩

#print axioms actual_minimum_pure_six_clock_step
#print axioms actual_minimum_tree_six_fibre_lift
#print axioms actual_minimum_nonaligned_grade_nine_fibre_lift
#print axioms actual_minimum_nonaligned_grade_ten_fibre_lift

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
