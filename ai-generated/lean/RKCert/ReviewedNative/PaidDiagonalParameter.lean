module
public import RKCert.ReviewedNative.PaidLocalizationTwoBank
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

namespace RKResearch.Certified.PaidDiagonalParameter

open PaidRingMomentDecoder

noncomputable def denominator (p : ℕ) : Polynomial ℤ :=
  (p.factorial : Polynomial ℤ) * Polynomial.X

abbrev Universal (p : ℕ) := Localization.Away (denominator p)

theorem denominator_ne_zero (p : ℕ) : denominator p ≠ 0 := by
  apply mul_ne_zero _ Polynomial.X_ne_zero
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)

instance universalIsDomain (p : ℕ) : IsDomain (Universal p) :=
  Localization.Away.isDomain (denominator_ne_zero p)

noncomputable def diagonal (p : ℕ) : Universal p :=
  (algebraMap (Polynomial ℤ) (Universal p)) (Polynomial.X : Polynomial ℤ)

theorem bothUnits (p : ℕ) : IsUnit ((p.factorial : Universal p) * diagonal p) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S:=Universal p) (denominator p)
  simpa only [denominator, diagonal, map_mul, map_natCast] using h

theorem paidFactorial (p : ℕ) : IsUnit (p.factorial : Universal p) :=
  isUnit_of_mul_isUnit_left (bothUnits p)

theorem unitDiagonal (p : ℕ) : IsUnit (diagonal p) :=
  isUnit_of_mul_isUnit_right (bothUnits p)

noncomputable def coefficient (p : ℕ) : FactorialLocalization p →+* Universal p :=
  factorialLocalization_toPaid (paidFactorial p)

theorem eval_diagonal (R : Type*) [CommRing R] (g : R) :
    (Polynomial.eval₂RingHom (Int.castRingHom R) g) Polynomial.X = g := by
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

noncomputable def toPaid {R : Type*} [CommRing R] {p : ℕ}
    (paid : IsUnit (p.factorial : R)) {g : R} (unit : IsUnit g) : Universal p →+* R :=
  IsLocalization.Away.lift (S:=Universal p)
    (g:=Polynomial.eval₂RingHom (Int.castRingHom R) g) (denominator p)
    (by rw [denominator, map_mul, map_natCast, eval_diagonal]; exact paid.mul unit)

theorem toPaid_diagonal {R : Type*} [CommRing R] {p : ℕ}
    (paid : IsUnit (p.factorial : R)) {g : R} (unit : IsUnit g) :
    toPaid paid unit (diagonal p) = g := by
  unfold toPaid diagonal
  rw [IsLocalization.Away.lift_eq, eval_diagonal]

theorem toPaid_coefficient {R : Type*} [CommRing R] {p : ℕ}
    (paid : IsUnit (p.factorial : R)) {g : R} (unit : IsUnit g) :
    (toPaid paid unit).comp (coefficient p) = factorialLocalization_toPaid paid := by
  exact IsLocalization.ringHom_ext (Submonoid.powers (p.factorial : ℤ)) (Subsingleton.elim _ _)

noncomputable def fieldMap (p : ℕ) : Universal p →+* FractionRing (Universal p) := algebraMap _ _

theorem fieldMap_injective (p : ℕ) : Function.Injective (fieldMap p) :=
  IsFractionRing.injective _ _

theorem fieldMap_diagonal_ne_zero (p : ℕ) : fieldMap p (diagonal p) ≠ 0 :=
  ((unitDiagonal p).map (fieldMap p)).ne_zero

end RKResearch.Certified.PaidDiagonalParameter
