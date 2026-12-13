module

public import RKResearch.OrderConditions
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.Ideal.Quotient.Basic

public section

/-! # Native coefficient specialization

A unital coefficient map preserves exactly the reviewed matrix and tree
order conditions. Uniform lower triangular stage obstructions thereby
extend from fields to arbitrary nontrivial commutative rings. -/

namespace RKResearch

open scoped Matrix

universe u v

/-- In a lower triangular matrix the first coordinate where a column can be
nonzero sees only the diagonal. This is valid before choosing a field. -/
theorem lowerTriangular_mulVec_pivot {s : ℕ} {R : Type*} [CommSemiring R]
    {A : Matrix (Fin s) (Fin s) R} (ha : A.IsLowerTriangular) (i : Fin s)
    (v : Fin s → R) (hv : ∀ j, j < i → v j = 0) :
    (A *ᵥ v) i = A i i * v i := by
  rw [Matrix.mulVec_apply_eq_sum]
  apply Finset.sum_eq_single i
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hjl | hjr
    · rw [hv j hjl, mul_zero]
    · have hz : A i j = 0 := ha hjr
      rw [hz, zero_mul]
  · simp

section VolterraMatrix

variable {R : Type*} [CommRing R] {s : ℕ} {A : Matrix (Fin s) (Fin s) R}

/-- The Volterra matrix with any diagonal clock is again lower triangular. -/
theorem lowerTriangular_volterraMatrix (ha : A.IsLowerTriangular) (c : Fin s → R) :
    (Matrix.diagonal c * A - A * Matrix.diagonal c - A * A).IsLowerTriangular := by
  have hc : (Matrix.diagonal c).IsLowerTriangular := Matrix.blockTriangular_diagonal c
  exact ((hc.mul ha).sub (ha.mul hc)).sub (ha.mul ha)

/-- The two clock terms cancel at every diagonal entry. -/
theorem volterraMatrix_diagonal (ha : A.IsLowerTriangular) (c : Fin s → R) (i : Fin s) :
    (Matrix.diagonal c * A - A * Matrix.diagonal c - A * A) i i = -(A i i)^2 := by
  have hsq : (A * A) i i = A i i * A i i :=
    lowerTriangular_mulVec_pivot ha i (fun j => A j i) (fun j hj => ha hj)
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, hsq, pow_two]
  rw [mul_comm (c i) (A i i), sub_self, zero_sub]

/-- The Volterra matrix preserves a zero prefix and acts at its end by its diagonal. -/
theorem volterraMatrix_support_pivot (ha : A.IsLowerTriangular) (c : Fin s → R)
    (i : Fin s) (v : Fin s → R) (hv : ∀ j, j < i → v j = 0) :
    (∀ j, j < i → ((Matrix.diagonal c * A - A * Matrix.diagonal c - A * A) *ᵥ v) j = 0) ∧
      ((Matrix.diagonal c * A - A * Matrix.diagonal c - A * A) *ᵥ v) i =
        -(A i i)^2 * v i := by
  have h := lowerTriangular_volterraMatrix ha c
  constructor
  · intro j hj
    rw [lowerTriangular_mulVec_pivot h j v (fun k hk => hv k (hk.trans hj)),
      hv j hj, mul_zero]
  · rw [lowerTriangular_mulVec_pivot h i v hv, volterraMatrix_diagonal ha c i]

end VolterraMatrix

/-- Apply a consequence of the mapped order equations over all field
images to a nontrivial ring. The callback retains the coefficient map,
so it can transport additional hypotheses that really survive that map. -/
theorem HasOrder.of_all_field_images
    {ι : Type v} [Fintype ι] {R : Type u} [CommRing R] [Nontrivial R]
    {A : Matrix ι ι R} {b : ι → R} {p : ℕ} {C : Prop}
    (h : HasOrder p A b)
    (hf : ∀ (K : Type u) [Field K] (f : R →+* K),
      HasOrder p (A.map f) (f ∘ b) → C) : C := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal R
  let _ := hI
  let _ := Ideal.Quotient.field I
  let f := Ideal.Quotient.mk I
  exact hf (R ⧸ I) f (h.map f)

/-- Strict lower triangularity, including the entire diagonal, is preserved
when specializing the native order conditions through a maximal ideal. -/
theorem HasOrder.strict_lower_triangular_of_all_fields
    {ι : Type v} [Fintype ι] [LE ι] {R : Type u} [CommRing R] [Nontrivial R]
    {A : Matrix ι ι R} {b : ι → R} {p : ℕ} {C : Prop}
    (h : HasOrder p A b) (ha : ∀ i j, i ≤ j → A i j=0)
    (hf : ∀ (K : Type u) [Field K] (T : Matrix ι ι K) (w : ι → K),
      (∀ i j, i ≤ j → T i j=0) → HasOrder p T w → C) : C :=
  h.of_all_field_images (fun K _ f ord => hf K (A.map f) (f ∘ b)
    (fun i j hij => by rw [Matrix.map_apply, ha i j hij, map_zero]) ord)

/-- Uniform lower-triangular bounds descend through a maximal ideal. The
unital map is chosen by the proof and is not a hypothesis on the input. -/
theorem HasOrder.lower_triangular_of_all_fields
    {R : Type u} [CommRing R] [Nontrivial R] {s p : ℕ} {C : Prop}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (h : HasOrder p A b) (ha : A.IsLowerTriangular)
    (hf : ∀ (K : Type u) [Field K] (T : Matrix (Fin s) (Fin s) K) (w : Fin s → K),
      T.IsLowerTriangular → HasOrder p T w → C) : C :=
  h.of_all_field_images (fun K _ f ord => hf K (A.map f) (f ∘ b) (ha.map f) ord)

/-- Version preserving genuinely nonsingular diagonal entries. Unit
entries, not arbitrary nonzero entries, survive the proof's residue map. -/
theorem HasOrder.unit_diagonal_of_all_fields
    {R : Type u} [CommRing R] [Nontrivial R] {s p : ℕ} {C : Prop}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (h : HasOrder p A b) (ha : A.IsLowerTriangular) (hu : ∀ i, IsUnit (A i i))
    (hf : ∀ (K : Type u) [Field K] (T : Matrix (Fin s) (Fin s) K) (w : Fin s → K),
      T.IsLowerTriangular → (∀ i, T i i ≠ 0) → HasOrder p T w → C) : C :=
  h.of_all_field_images (fun K _ f ord => hf K (A.map f) (f ∘ b) (ha.map f)
    (fun i => ((hu i).map f).ne_zero) ord)

end RKResearch
