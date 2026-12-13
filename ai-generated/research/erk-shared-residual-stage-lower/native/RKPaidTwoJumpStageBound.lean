module

public import RKCert.ReviewedNative.Chronological.ERKTwoJumpConditional
public import RKPaidGradeFiveSurplus

import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The ordinary explicit two-jump bound over fields and rings

Only the existing finite-paid grade-five theorem discharges the base
input. Residue specialization preserves the denominator-cleared
order equations and the original chronological stage count.
-/

namespace RKResearch.Certified.Graded.ForwardPaid

open RKResearch

/-- Ordinary explicit order p ≥ 12 requires at least 2p−6 stages
over any field. The order equations themselves pay the characteristic. -/
theorem order_two_mul_sub_six_le_stages_field {K : Type*} [Field K] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b) (hp : 12 ≤ p) :
    2*p-6 ≤ s :=
  order_two_mul_sub_six_le_stages_of_base strict ho hp
    (original_grade_five_surplus_paid strict ho (by omega))

/-- Ordinary explicit order p ≥ 12 requires at least 2p−6 stages
over every nonzero commutative unital ring, with no integrality or
characteristic assumption on that ring. -/
theorem order_two_mul_sub_six_le_stages_ring {R : Type*} [CommRing R] [Nontrivial R]
    {s p : ℕ} {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b) (hp : 12 ≤ p) :
    2*p-6 ≤ s := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal (α:=R)
  let := hI
  let := Ideal.Quotient.field I
  let f := Ideal.Quotient.mk I
  have strict' : ∀ i j, i ≤ j → (A.map f) i j = 0 := by
    intro i j h
    change f (A i j) = 0
    rw [strict i j h, map_zero]
  exact order_two_mul_sub_six_le_stages_field strict' (ho.map f) hp

end RKResearch.Certified.Graded.ForwardPaid
