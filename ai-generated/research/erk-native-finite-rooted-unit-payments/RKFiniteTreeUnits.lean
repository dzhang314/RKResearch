module

public import RKCert.ReviewedNative.GradedDefects
public import Mathlib.Data.Nat.Factorial.Basic

import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Finite rooted numerator and forest-factorial payments are available
without an output row. This lets a separated physical prefix use exactly
the finite units inherited from a larger tableau's coefficient field. -/

namespace RKResearch.Certified.Graded

open RKResearch FiniteRootedTree
open scoped FiniteRootedTree

variable {R : Type*} [CommRing R] {p : ℕ}

abbrev NaturalUnits (R : Type*) [CommRing R] (p : ℕ) : Prop :=
  ∀ n : ℕ, 0<n → n≤p → IsUnit (n : R)

theorem naturalUnits_of_factorial (h : IsUnit (p.factorial : R)) :
    NaturalUnits R p := by
  intro n positive bounded
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial positive bounded)) h

theorem naturalUnits_of_order {ι : Type*} [Fintype ι] {A : Matrix ι ι R} {b : ι→R}
    (ho : HasOrder p A b) : NaturalUnits R p :=
  fun _ h1 h2=>ho.natCast_isUnit h1 h2

/-- Each forest-factorial is a product of positive proper subtree
orders, and so is a unit under their finite paid integer range. -/
theorem forestFactorial_isUnit_of_naturalUnits (unit : NaturalUnits R p)
    (t : FiniteRootedTree) (ht : (t.order:ℕ)≤p) :
    IsUnit (((t.forestFactorial:ℕ):R)) := by
  induction t with
  | leaf => simp
  | butcherProduct u v ihu ihv =>
    simp only [order,PNat.add_coe] at ht
    rw [forestFactorial,PNat.mul_coe,PNat.mul_coe,Nat.cast_mul,Nat.cast_mul]
    exact (ihu (by omega)).mul
      ((unit (v.order:ℕ) v.order.pos (by omega)).mul (ihv (by omega)))

theorem mat_zeroSpace_of_naturalUnits {ι : Type*} [Fintype ι] (A : Matrix ι ι R)
    (unit : NaturalUnits R p) (j : ℕ) (pay : j+1≤p) :
    zeroSpace A j≤(zeroSpace A (j+1)).comap (mat A) :=
  mat_zeroSpace_of_unit A j (fun t ht => unit (t.order:ℕ) t.order.pos (ht.trans pay))

end RKResearch.Certified.Graded
