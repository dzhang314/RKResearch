module

public import RKCert.ReviewedNative.FormalSquareDescent
public import RKCert.ReviewedNative.UnitBetaSquareMass
public import RKCert.ReviewedNative.TwoRootIntervalWitness
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section

namespace RKCert.ReviewedNative.UnitBetaSquareMass

open Polynomial RKCert.Endpoint

/-- Intertwine the two normalized endpoint functionals directly. -/
theorem mass_map {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    (e : K →+* L) (P : K[X]) : mass (P.map e) = e (mass P) := by
  have eval_map_at (Q : K[X]) (x : K) : (Q.map e).eval (e x) = e (Q.eval x) := by
    rw [eval_map, eval₂_at_apply]
  rw [← derivative_formalPrimitive P, ← derivative_map, mass_derivative, mass_derivative,
    map_sub, ← eval_map_at, ← eval_map_at, map_one, map_zero]

end RKCert.ReviewedNative.UnitBetaSquareMass

namespace RKCert.ReviewedNative.FiniteGaussianNodalLift

open Polynomial UnitBetaSquareMass FormalSquareDescent

variable {K L : Type*} [Field K] [Field L]
  [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder L] [IsStrictOrderedRing L]

/-- The charged degree is that of Q, not of the full test. -/
def IntervalWitness (d : ℕ) (l r : K) : Prop :=
  ∃ Q : K[X], Q.natDegree ≤ d ∧ 0 < mass (intervalFactor l r * Q^2)

theorem intervalWitness_map_iff (e : K →+* L) (ord : StrictMono e) (d : ℕ) (l r : K) :
    IntervalWitness d (e l) (e r) ↔ IntervalWitness d l r := by
  have comm (P : K[X]) :
      weighted mass (intervalFactor (e l) (e r)) (P.map e) =
        e (weighted mass (intervalFactor l r) P) := by
    rw [weighted_apply, weighted_apply, ← mass_map]
    simp only [intervalFactor, Polynomial.map_mul, Polynomial.map_sub, map_C, map_X]
  constructor
  · rintro ⟨P, pd, pos⟩
    exact exists_positive_square_of_map e ord comm pd pos
  · rintro ⟨P, pd, pos⟩
    refine ⟨P.map e, natDegree_map_le.trans pd, ?_⟩
    have good := ord pos
    rw [map_zero, ← mass_map] at good
    simpa only [intervalFactor, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      map_C, map_X] using good

/-- Only the rational endpoints are shared. Neither field has to
embed into the other, and neither needs to be Archimedean. -/
theorem IntervalWitness.transfer {l r : ℚ} {d : ℕ} (h : IntervalWitness d (l : L) (r : L)) :
    IntervalWitness d (l : K) (r : K) :=
  (intervalWitness_map_iff (Rat.castHom K) Rat.cast_strictMono d l r).mpr
    ((intervalWitness_map_iff (Rat.castHom L) Rat.cast_strictMono d l r).mp h)

/-- No bounds or distinctness are imposed on the quadrature nodes. -/
theorem ExactRule.exists_pos_of_intervalWitness
    {ι : Type*} {s : Finset ι} {x μ : ι → K} {d m : ℕ}
    (law : ExactRule mass s x μ m) (nn : ∀ i ∈ s, 0 ≤ μ i)
    {l r : K} (lr : l ≤ r) (h : IntervalWitness d l r) (pay : 2+2*d ≤ m) :
    ∃ i ∈ s, 0 < μ i ∧ l < x i ∧ x i < r := by
  obtain ⟨Q,qd,pos⟩ := h
  have right : (C r - X).natDegree ≤ 1 := by
    rw [← neg_sub, natDegree_neg]
    exact natDegree_X_sub_C_le _
  have cost : (intervalFactor l r).natDegree ≤ 2 :=
    natDegree_mul_le_of_le (natDegree_X_sub_C_le l) right
  exact law.exists_pos_in_interval_of_square lr
    (fun i hi => mul_nonneg (nn i hi) (sq_nonneg _))
    ((natDegree_mul_le_of_le cost (natDegree_pow_le_of_le 2 qd)).trans pay) pos

end RKCert.ReviewedNative.FiniteGaussianNodalLift
