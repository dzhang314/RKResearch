module

public import RKCert.ReviewedNative.ScalarFibreReduction
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Evaluation of rational expressions over a complete modular fibre

A common numerator and denominator relate a physical field value to a value
in the reduced scalar algebra. Inverses may be taken only after their images
have been shown to be units in that entire algebra. -/

namespace RKResearch.Certified.Graded.ScalarFibreReduction

open Polynomial

/-- Normalized fractions need not be written down during a circuit check.
This relation records their existence and controls their denominators. -/
def Presented {A K Q : Type*} [CommRing A] [CommRing K] [CommRing Q]
    (f : A →+* K) (q : A →+* Q) (x : K) (z : Q) : Prop :=
  ∃ a b : A, IsUnit (q b) ∧ x * f b = f a ∧ z * q b = q a

section Ring

variable {A K Q : Type*} [CommRing A] [CommRing K] [CommRing Q]
variable {f : A →+* K} {q : A →+* Q} {x y : K} {z w : Q}

theorem Presented.of_source (f : A →+* K) (q : A →+* Q) (a : A) :
    Presented f q (f a) (q a) :=
  ⟨a, 1, by simp, by simp, by simp⟩

theorem Presented.neg (h : Presented f q x z) : Presented f q (-x) (-z) := by
  obtain ⟨a, b, u, e, r⟩ := h
  exact ⟨-a, b, u, by rw [neg_mul, e, map_neg], by rw [neg_mul, r, map_neg]⟩

theorem Presented.add (h : Presented f q x z) (i : Presented f q y w) :
    Presented f q (x + y) (z + w) := by
  obtain ⟨a, b, u, e, r⟩ := h
  obtain ⟨c, d, v, j, k⟩ := i
  refine ⟨a * d + c * b, b * d, by simpa only [map_mul] using u.mul v, ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_mul, ← e, ← j]
    ring
  · rw [map_add, map_mul, map_mul, map_mul, ← r, ← k]
    ring

theorem Presented.mul (h : Presented f q x z) (i : Presented f q y w) :
    Presented f q (x * y) (z * w) := by
  obtain ⟨a, b, u, e, r⟩ := h
  obtain ⟨c, d, v, j, k⟩ := i
  refine ⟨a * c, b * d, by simpa only [map_mul] using u.mul v, ?_, ?_⟩
  · rw [map_mul, map_mul, ← e, ← j]
    ring
  · rw [map_mul, map_mul, ← r, ← k]
    ring

/-- A unit in the reduced fibre proves nonvanishing in the physical target;
a nonzero nonunit in the reduced fibre would not suffice. -/
theorem Presented.ne_zero_of_isUnit (h : Presented f q x z)
    (reflects : ∀ a, IsUnit (q a) → f a ≠ 0) (unit : IsUnit z) : x ≠ 0 := by
  obtain ⟨a, b, u, e, r⟩ := h
  have ua : IsUnit (q a) := r ▸ unit.mul u
  intro zero
  exact reflects a ua (by rw [← e, zero, zero_mul])

end Ring

/-- An inverse can be taken at the same time in both circuits. The quotient
need not be a field; B is any checked inverse in the quotient. -/
theorem Presented.inv {A K Q : Type*} [CommRing A] [Field K] [CommRing Q]
    {f : A →+* K} {q : A →+* Q} {x : K} {z B : Q} (h : Presented f q x z)
    (reflects : ∀ a, IsUnit (q a) → f a ≠ 0) (inverse : B * z = 1) :
    Presented f q x⁻¹ B := by
  have unit : IsUnit z := isUnit_iff_exists_inv'.mpr ⟨B, inverse⟩
  have live := h.ne_zero_of_isUnit reflects unit
  obtain ⟨a, b, u, e, r⟩ := h
  exact ⟨b, a, r ▸ unit.mul u,
    by rw [← e, ← mul_assoc, inv_mul_cancel₀ live, one_mul],
    by rw [← r, ← mul_assoc, inverse, one_mul]⟩

/-- The full polynomial quotient, reduced at any good coefficient map,
has the reflection property required by all preceding circuit rules. -/
theorem eval_ne_zero_of_isUnit_mk {R S K : Type*} [CommRing R] [CommRing S]
    [IsDomain S] [CommRing K] (ρ : R →+* S) (ι : R →+* K)
    (faithful : Function.Injective ι) (D W : R[X]) (degree : D.natDegree ≠ 0)
    (leading : ρ D.leadingCoeff ≠ 0) (x : K) (root : D.eval₂ ι x = 0)
    (unit : IsUnit (AdjoinRoot.mk (D.map ρ) (W.map ρ))) : W.eval₂ ι x ≠ 0 := by
  obtain ⟨z, e⟩ := isUnit_iff_exists_inv'.mp unit
  obtain ⟨B, rfl⟩ := AdjoinRoot.mk_surjective z
  apply eval_ne_zero_of_reduced_inverse ρ ι faithful D W degree leading B _ x root
  apply AdjoinRoot.mk_eq_zero.mp
  rw [map_sub, map_one, map_mul, e, sub_self]

end RKResearch.Certified.Graded.ScalarFibreReduction
