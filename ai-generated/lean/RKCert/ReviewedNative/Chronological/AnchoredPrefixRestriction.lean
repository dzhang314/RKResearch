module

public import RKCert.ReviewedNative.Chronological.AnchoredPrefixPencil

public section

/-! # The prefix quotient, primitive, and clock restrict together -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {K : Type*} [Field K] {n b c : ℕ}

/-- The physical coordinates of an earlier prefix form a literal
subset of a later prefix. -/
@[expose] def physicalPrefixInclusion (bc : b ≤ c) :
    PhysicalPrefix n b ↪ PhysicalPrefix n c :=
  ⟨fun i => ⟨i.val, i.property.1, i.property.2.trans_le bc⟩,
    fun _ _ e => Subtype.ext (congrArg (fun i : PhysicalPrefix n c => i.val) e)⟩

/-- Truncate a physical state to an earlier prefix. -/
@[expose] def physicalPrefixRestriction (bc : b ≤ c) :
    (PhysicalPrefix n c → K) →ₗ[K] (PhysicalPrefix n b → K) :=
  LinearMap.funLeft K K (physicalPrefixInclusion bc)

/-- Truncation induces a map of the respective error quotients. -/
noncomputable def prefixQuotientRestriction (W : Submodule K (Fin n → K)) (bc : b ≤ c) :
    ((PhysicalPrefix n c → K) ⧸ prefixErrors W c) →ₗ[K]
      ((PhysicalPrefix n b → K) ⧸ prefixErrors W b) :=
  (prefixErrors W c).liftQ ((prefixErrors W b).mkQ.comp (physicalPrefixRestriction bc)) (by
    rintro _ ⟨w, hw, rfl⟩
    apply LinearMap.mem_ker.mpr
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, hw, rfl⟩)

@[simp] theorem prefixQuotientRestriction_mkQ (W : Submodule K (Fin n → K))
    (bc : b ≤ c) (v : PhysicalPrefix n c → K) :
    prefixQuotientRestriction W bc ((prefixErrors W c).mkQ v) =
      (prefixErrors W b).mkQ (physicalPrefixRestriction bc v) := by
  change ((prefixQuotientRestriction W bc).comp (prefixErrors W c).mkQ) v = _
  rw [prefixQuotientRestriction, Submodule.liftQ_mkQ]
  rfl

/-- A triangular primitive commutes with truncation after taking
the respective error quotients. -/
theorem prefixPrimitive_restrict (M : Matrix (Fin n) (Fin n) K)
    (tri : ∀ i j, i.val < j.val → M i j = 0)
    (W : Submodule K (Fin n → K)) (bc : b ≤ c) :
    (prefixQuotientRestriction W bc).comp (prefixPrimitive M W c) =
      (prefixPrimitive M W b).comp (physicalPrefixRestriction bc) := by
  classical
  apply LinearMap.ext
  intro v
  simp only [prefixPrimitive, LinearMap.comp_apply, prefixQuotientRestriction_mkQ]
  apply congrArg (prefixErrors W b).mkQ
  funext i
  let f : PhysicalPrefix n b ↪ PhysicalPrefix n c := physicalPrefixInclusion bc
  let g (j : PhysicalPrefix n c) := M i.val j.val * v j
  change (∑ j, g j) = ∑ j : PhysicalPrefix n b, g (f j)
  calc
    _ = ∑ j ∈ Finset.univ.map f, g j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro j _ off
      have past : b ≤ j.val.val := by
        apply Nat.le_of_not_gt
        intro hj
        let k : PhysicalPrefix n b := ⟨j.val,j.property.1,hj⟩
        exact off (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, Subtype.ext rfl⟩)
      exact mul_eq_zero_of_left (tri i.val j.val (i.property.2.trans_le past)) _
    _ = _ := Finset.sum_map _ _ _

/-- The diagonal clock commutes with the same quotient restriction. -/
theorem prefixClock_restrict (x : Fin n → K) (W : Submodule K (Fin n → K))
    (bc : b ≤ c) :
    (prefixQuotientRestriction W bc).comp (prefixClock x W c) =
      (prefixClock x W b).comp (physicalPrefixRestriction bc) := by
  apply LinearMap.ext
  intro v
  simp only [prefixClock, LinearMap.comp_apply, prefixQuotientRestriction_mkQ]
  rfl

end RKResearch.Certified.Graded.Chronological
