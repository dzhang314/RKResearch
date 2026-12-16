module

public import RKCert.ReviewedNative.Chronological.AnchoredPrefixRestriction

public section

/-! # The three truncation identities in arbitrary quotient charts -/

namespace RKResearch.Certified.Graded.Chronological

variable {K κ κ' : Type*} [Field K] [Fintype κ] [DecidableEq κ]
  {n b c : ℕ}

/-- Passage through arbitrary quotient charts preserves the exact
three commuting restriction identities for the observation,
primitive, and clock. -/
theorem prefixReads_restrict_matrix
    (M : Matrix (Fin n) (Fin n) K) (tri : ∀ i j, i.val < j.val → M i j = 0)
    (clk : Fin n → K) (W : Submodule K (Fin n → K)) (bc : b ≤ c)
    (J : ((PhysicalPrefix n c → K) ⧸ prefixErrors W c) ≃ₗ[K] (κ → K))
    (J' : ((PhysicalPrefix n b → K) ⧸ prefixErrors W b) ≃ₗ[K] (κ' → K)) :
    let P := (physicalPrefixRestriction (K := K) (n := n) bc).toMatrix'
    let L := (((J'.toLinearMap).comp (prefixQuotientRestriction W bc)).comp J.symm.toLinearMap).toMatrix'
    let Q := (J.toLinearMap.comp (prefixErrors W c).mkQ).toMatrix'
    let D := (J.toLinearMap.comp (prefixPrimitive M W c)).toMatrix'
    let T := (J.toLinearMap.comp (prefixClock clk W c)).toMatrix'
    let Q' := (J'.toLinearMap.comp (prefixErrors W b).mkQ).toMatrix'
    let D' := (J'.toLinearMap.comp (prefixPrimitive M W b)).toMatrix'
    let T' := (J'.toLinearMap.comp (prefixClock clk W b)).toMatrix'
    Q'*P = L*Q ∧ D'*P = L*D ∧ T'*P = L*T := by
  let Ib := PhysicalPrefix n b
  let Ic := PhysicalPrefix n c
  let R := physicalPrefixRestriction (K := K) (n := n) bc
  let F := prefixQuotientRestriction W bc
  let A := ((J'.toLinearMap).comp F).comp J.symm.toLinearMap
  have commutator
      (H : (Ic → K) →ₗ[K] ((Ic → K) ⧸ prefixErrors W c))
      (H' : (Ib → K) →ₗ[K] ((Ib → K) ⧸ prefixErrors W b))
      (comm : F.comp H = H'.comp R) :
      (J'.toLinearMap.comp H').toMatrix' * R.toMatrix' =
        A.toMatrix' * (J.toLinearMap.comp H).toMatrix' := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp]
    apply congrArg LinearMap.toMatrix'
    apply LinearMap.ext
    intro v
    change J' (H' (R v)) = J' (F (J.symm (J (H v))))
    rw [J.symm_apply_apply]
    exact congrArg J' (LinearMap.congr_fun comm v).symm
  exact ⟨commutator _ _ (LinearMap.ext (prefixQuotientRestriction_mkQ W bc)),
    commutator _ _ (prefixPrimitive_restrict M tri W bc),
    commutator _ _ (prefixClock_restrict clk W bc)⟩

/-- The constant restriction matrix is still literal row selection
after scalar extension. -/
theorem physicalPrefixRestriction_map_mul {F β : Type*} [Field F]
    (σ : K →+* F) (bc : b ≤ c) (U : Matrix (PhysicalPrefix n c) β F) :
    ((physicalPrefixRestriction (K := K) (n := n) bc).toMatrix'.map σ)*U =
      U.submatrix (physicalPrefixInclusion bc) id := by
  classical
  let R := physicalPrefixRestriction (K := F) (n := n) bc
  have lifted : (physicalPrefixRestriction (K := K) (n := n) bc).toMatrix'.map σ = R.toMatrix' := by
    ext i j
    change σ ((Pi.single j 1 : PhysicalPrefix n c → K) (physicalPrefixInclusion bc i)) =
      (Pi.single j 1 : PhysicalPrefix n c → F) (physicalPrefixInclusion bc i)
    by_cases h : physicalPrefixInclusion bc i = j
    · simp [h]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]
  rw [lifted]
  ext i j
  exact congrFun (LinearMap.toMatrix'_mulVec R (fun k => U k j)) i

end RKResearch.Certified.Graded.Chronological
