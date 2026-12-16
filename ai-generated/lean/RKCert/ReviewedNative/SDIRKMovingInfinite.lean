module

public import RKCert.ReviewedNative.SDIRKMovingWidth
import Mathlib.Data.Fintype.EquivFin
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The same exact moving construction on arbitrary infinite fields -/

namespace RKResearch.Certified.SDIRKReusableCohorts

open scoped Matrix

/-- The actual exact-order moving construction only uses a finite
set of permitted coefficient choices, not a finite field. -/
theorem exists_paidExactMoving_bounded_on_box {K : Type*} [Field K]
    (p : ℕ) (positive : 0<p) (box : Finset K) (wide : 5*p<box.card) (paid : (p.factorial : K) ≠ 0) :
    ∃ (s : ℕ) (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K),
      24*s≤3*(p*p)+8*(p*Nat.sqrt p)+2400*p ∧
      A.IsLowerTriangular ∧ (∀ i, A i i=1) ∧ HasOrder p A b ∧ ¬HasOrder (p+1) A b := by
  obtain ⟨A,b,lower,diag,order,exactOrder⟩ := exists_paidExactMoving_on_box p positive box wide paid
  exact ⟨movingExactWidth p,A,b,movingExactWidth_le_scaled p positive,lower,diag,order,exactOrder⟩

/-- An arbitrary infinite field supplies a finite search box of
size 5p+1. Only nonvanishing of the paid factorial is required. -/
theorem exists_paidExactMoving_bounded_on_infinite_field {K : Type*} [Field K] [Infinite K]
    (p : ℕ) (positive : 0<p) (paid : (p.factorial : K) ≠ 0) :
    ∃ (s : ℕ) (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K),
      24*s≤3*(p*p)+8*(p*Nat.sqrt p)+2400*p ∧
      A.IsLowerTriangular ∧ (∀ i, A i i=1) ∧ HasOrder p A b ∧ ¬HasOrder (p+1) A b := by
  obtain ⟨box,card⟩ := Infinite.exists_subset_card_eq K (5*p+1)
  exact exists_paidExactMoving_bounded_on_box p positive box (by omega) paid

/-- In characteristic zero the factorial is always paid. In
particular this is an unconditional exact-order strict SDIRK
upper on the rational and real fields, at every positive order. -/
theorem exists_exactMoving_bounded_charZero {K : Type*} [Field K] [CharZero K]
    (p : ℕ) (positive : 0<p) :
    ∃ (s : ℕ) (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K),
      24*s≤3*(p*p)+8*(p*Nat.sqrt p)+2400*p ∧
      A.IsLowerTriangular ∧ (∀ i, A i i=1) ∧ HasOrder p A b ∧ ¬HasOrder (p+1) A b := by
  exact @exists_paidExactMoving_bounded_on_infinite_field K _
    (Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective) p positive
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))

end RKResearch.Certified.SDIRKReusableCohorts
