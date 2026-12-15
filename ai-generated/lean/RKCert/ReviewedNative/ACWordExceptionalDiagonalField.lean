module

public import RKCert.ReviewedNative.FieldAvoidance
public import RKCert.ReviewedNative.NonsingularACWordStageFloor

public section

/-! # Preserve the nonexceptional diagonals of a reviewed word tableau

The diagonals outside the exceptional set need not be units in the ring.
Their product must survive in one field, along with any optional marker.
Separate nonnilpotence does not suffice: in a product of two fields,
`(1,0)` and `(0,1)` are each nonnilpotent, but their product is zero.
-/

namespace RKResearch.Certified.Graded

universe u
open scoped BigOperators Matrix
open RKCert.ReviewedNative (with_nonnilpotent_field)

variable {R : Type u} [CommRing R] {p s : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}

/-- Keep both a marker and all diagonal entries outside the exceptional set
nonzero in one field image of the actual A,C word equations. -/
theorem HasACWordOrder.of_field_images_of_nonnilpotent_diagonal_off
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (S : Finset (Fin s)) {d : R}
    (live : ¬ IsNilpotent (d * (∏ i ∈ Finset.univ \ S, A i i))) {C : Prop}
    (fieldProof : ∀ (K : Type u) [Field K] (f : R →+* K), f d ≠ 0 →
      HasACWordOrder p (A.map f) (f ∘ b) → (A.map f).IsLowerTriangular →
      (zeroDiagonalSites (A.map f) Finset.univ).card ≤ S.card → C) : C := by
  classical
  apply with_nonnilpotent_field live
  intro K _ f keep
  rw [map_mul, map_prod] at keep
  have hd : f d ≠ 0 := fun h => keep (by rw [h, zero_mul])
  have product : (∏ i ∈ Finset.univ \ S, f (A i i)) ≠ 0 := fun h => keep (by rw [h, mul_zero])
  apply fieldProof K f hd (ho.map f) (ha.map f)
  apply Finset.card_le_card
  intro i hi
  by_contra outside
  have atI := Finset.prod_ne_zero_iff.mp product i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, outside⟩)
  exact atI (mem_zeroDiagonalSites_iff.mp hi).2

/-- A nonnilpotent product outside the exceptions pays the same rank floor
as the unit-diagonal-off hypothesis. -/
theorem HasACWordOrder.stageFloor_of_nonnilpotent_diagonal_off
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (S : Finset (Fin s))
    (live : ¬ IsNilpotent (∏ i ∈ Finset.univ \ S, A i i)) (hp : 0 < p) :
    localNullityCutFloor p S.card ≤ s :=
  ho.of_field_images_of_nonnilpotent_diagonal_off ha S (d:=1) (by simpa only [one_mul] using live)
    (fun _ _ _ _ order tri cap => order.zero_diagonal_stageFloor_field tri cap hp)

end RKResearch.Certified.Graded
