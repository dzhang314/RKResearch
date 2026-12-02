module

public import RKProfileMultiplierSplit
public import RKAffineCoordinateRoom
public import ERK12WidthEighteenQuarticThreeFibre
public import ERK12WidthEighteenFeatureMultipliers

@[expose] public section

/-! # Actual affine feature rooms in the invariant quartic-rank-three chart -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module
open scoped Classical BigOperators

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

private theorem actual_tree_space_one (g : ℕ) : (1 : Fin 18 → K)∈treeSpace A g := by
  change Φ FiniteRootedTree.leaf A∈_
  exact Φ_mem_treeSpace _ _ (by simp [FiniteRootedTree.order])

/-- Equality of the whole actual quartic feature always implies equality
of the original physical clock, not just of a projected clock. -/
theorem actual_quartic_feature_same_clock {i j : Fin 18}
    (same : ProfileEq (treeSpace A 4) i j) : nodes A i=nodes A j := by
  have cert : normTree A (clockTree 1)∈treeSpace A 4 :=
    (treeSpace A 4).smul_mem _ (Φ_mem_treeSpace _ _ (by rw [order_clockTree]; decide))
  have e := same _ cert
  simpa only [normTree_clockTree,pow_one] using e

/-- A single genuine degree-five parameter gives the exact local numerical
room on every physical quartic feature. The affine formula is equality of
rooms, not containment in a freely chosen two-dimensional surrogate. -/
theorem actual_quartic_three_feature_affine
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f4 : WidthPureRank A 4=3) (f6 : WidthPureRank A 6=6)
    (nonaligned : firstSeed A b≠0) :
    ∃ w∈treeSpace A 5, ∀ x : ProfileSite (treeSpace A 4),
      profileColumns (treeSpace A 4) (treeSpace A 9) x=
        affineColumns (profileRestrict (treeSpace A 4) x w) := by
  let F := treeSpace A 4
  let E := treeSpace A 9
  obtain ⟨w,hw,read⟩ := actual_quartic_three_quintic_fibre_affine strict ho f4 f6
  refine ⟨w,hw,fun x=>?_⟩
  let R := profileRestrict F x
  change E.map R=affineColumns (R w)
  obtain ⟨i,ix⟩ := profileSiteOf_surjective F x
  have same (j : ProfileFibre F x) : ProfileEq F j.val i :=
    profileSiteOf_eq_iff.mp (j.property.trans ix.symm)
  apply le_antisymm
  · intro y hy
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨z,hz,zEq⟩ := actual_minimum_nonaligned_grade_nine_fibre_lift
      strict ho f6 nonaligned (nodes A i) hv
    obtain ⟨g,hg,a,aff⟩ := read (nodes A i) z hz
    apply mem_affineColumns_iff.mpr
    refine ⟨g i,a,fun j=>?_⟩
    change v j.val=g i+a*w j.val
    have c := actual_quartic_feature_same_clock (same j)
    rw [←zEq j.val c,aff j.val c,(same j) _ hg]
  · have oneR : R (1 : Fin 18 → K)=(1 : ProfileFibre F x → K) := by
      funext j
      rfl
    apply sup_le
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
        ⟨1,actual_tree_space_one 9,oneR⟩
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr
        (Submodule.mem_map_of_mem (treeSpace_mono A (by decide : 5≤9) hw))

/-- The exact physical deficits sum to two, without identifying the
feature labels with just the clock values. The characteristic-zero
assumption here is from the actual RK numerical ranks. -/
theorem actual_invariant_quartic_feature_deficits
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (stable : (annih (treeSpace A 9)).map (diag (nodes A))≤annih (treeSpace A 9)) :
    (∑ x : ProfileSite (treeSpace A 4), (Fintype.card (ProfileFibre (treeSpace A 4) x)
      -finrank K (profileColumns (treeSpace A 4) (treeSpace A 9) x)))=2 := by
  let F := treeSpace A 4
  let E := treeSpace A 9
  have mask (i : Fin 18) (v : Fin 18 → K) (hv : v∈E) : profileIndicator F i*v∈E :=
    profileIndicator_mul_mem (actual_nonaligned_ninth_quartic_multipliers strict ho f6 nonaligned stable) i hv
  rw [←finrank_annih_eq_sum_profileDeficits mask]
  have R := actual_minimum_nonaligned_clock_tight strict ho f6 nonaligned
  have e := finrank_annih E
  rw [Fintype.card_fin] at e
  change WidthTreeRank A 9+finrank K (annih E)=18 at e
  rw [R.rankNine] at e
  omega

/-- In the all-algebraic feature branch, the original grade-nine room is
itself a coordinate algebra, even if two distinct features share a clock. -/
theorem actual_invariant_feature_algebras_join
    (strict : ∀ i j, i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) (nonaligned : firstSeed A b≠0)
    (stable : (annih (treeSpace A 9)).map (diag (nodes A))≤annih (treeSpace A 9))
    (locally : ∀ x : ProfileSite (treeSpace A 4),
      let L := profileColumns (treeSpace A 4) (treeSpace A 9) x
      ∀ u∈L, ∀ v∈L, u*v∈L) :
    ∀ u∈treeSpace A 9, ∀ v∈treeSpace A 9, u*v∈treeSpace A 9 := by
  let F := treeSpace A 4
  let E := treeSpace A 9
  have mask (i : Fin 18) (v : Fin 18 → K) (hv : v∈E) : profileIndicator F i*v∈E :=
    profileIndicator_mul_mem (actual_nonaligned_ninth_quartic_multipliers strict ho f6 nonaligned stable) i hv
  intro u hu v hv
  apply (mem_profileColumns_iff mask).mpr
  intro x
  have p := locally x _ ((mem_profileColumns_iff mask).mp hu x)
    _ ((mem_profileColumns_iff mask).mp hv x)
  have eq : profileRestrict F x (u*v)=(profileRestrict F x u)*(profileRestrict F x v) := by
    funext j
    rfl
  exact eq.symm ▸ p

#print axioms actual_quartic_feature_same_clock
#print axioms actual_quartic_three_feature_affine
#print axioms actual_invariant_quartic_feature_deficits
#print axioms actual_invariant_feature_algebras_join

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
