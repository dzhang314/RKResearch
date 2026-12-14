module

public import RKCert.ReviewedNative.TwoRootIntervalWitness
public import RKCert.ReviewedNative.UnitBetaSquareMass
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! One two-root complement for the three endpoint weights needed by
concave target filters. The exact-rule consumer never inspects roots. -/
namespace RKCert.ReviewedNative.FiniteGaussianNodalLift

open Polynomial UnitBetaSquareMass

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- All three strict inequalities use the same polynomial. -/
def ThreeBetaIntervalWitness (d : ℕ) (l r : K) : Prop :=
  ∃ Q : K[X], Q.natDegree ≤ d ∧
    0 < mass (X * (intervalFactor l r * Q^2)) ∧
    0 < mass ((1-X) * (intervalFactor l r * Q^2)) ∧
    0 < mass ((X*(1-X)) * (intervalFactor l r * Q^2))

theorem exists_threeBetaInterval_of_two_roots
    {L : K[X]} {n : ℕ} (Lnz : L ≠ 0) (Ld : L.natDegree ≤ n)
    (orth : ∀ P : K[X], P.natDegree < n → mass (L*P) = 0)
    {l u v r : K} (lu : l < u) (uv : u < v) (vr : v < r)
    (hu : L.IsRoot u) (hv : L.IsRoot v) :
    ThreeBetaIntervalWitness (n-2) l r := by
  obtain ⟨Q, qd, Qnz, fact⟩ := exists_complement_of_two_roots Lnz Ld uv.ne hu hv
  have outer (H U : K[X]) (a : K) (a0 : a ≤ 0) (Ud : U.natDegree ≤ 1)
      (shape : H = C a*((X-C u)*(X-C v)) + U)
      (pos : ∀ P : K[X], P ≠ 0 → 0 < mass (H*P^2)) :
      0 < mass (H*(intervalFactor l r * Q^2)) := by
    have pay : (U*Q).natDegree < n :=
      (natDegree_mul_le_of_le Ud (le_refl _)).trans_lt (by omega)
    have eq : H*(intervalFactor u v * Q^2) = C (-a)*L^2 - L*(U*Q) := by
      rw [shape, fact, intervalFactor, C_neg]
      ring
    have inner : 0 ≤ weighted mass H (intervalFactor u v * Q^2) := by
      rw [weighted_apply, eq, map_sub, mass_C_mul, orth _ pay, sub_zero]
      exact mul_nonneg (neg_nonneg.mpr a0) (square_pos Lnz).le
    simpa only [weighted_apply] using interval_square_pos_of_inner_nonneg (weighted mass H)
      pos lu uv vr Qnz inner
  let R : K[X] := C (1-u-v)*X + C (u*v)
  have rd : R.natDegree ≤ 1 := by
    exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (by simp)) (by rw [natDegree_C]; omega)
  refine ⟨Q, by omega, ?_, ?_, ?_⟩
  · exact outer X X 0 le_rfl (by simp) (by simp) (fun P h => by
      simpa [betaWeight] using mass_beta_square_pos (K := K) 1 0 h)
  · exact outer (1-X) (1-X) 0 le_rfl
      ((natDegree_sub_le (1 : K[X]) X).trans (by simp)) (by simp) (fun P h => by
        simpa [betaWeight] using mass_beta_square_pos (K := K) 0 1 h)
  · refine outer (X*(1-X)) R (-1) (neg_nonpos.mpr zero_le_one) rd ?_ ?_
    · simp only [R, C_sub, C_mul, C_neg, C_1]
      ring
    · intro P h
      simpa [betaWeight] using mass_beta_square_pos (K := K) 1 1 h

theorem ThreeBetaIntervalWitness.positive_combination
    {d : ℕ} {l r a b c : K} (h : ThreeBetaIntervalWitness d l r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (live : 0 < a ∨ 0 < b ∨ 0 < c) :
    ∃ Q : K[X], Q.natDegree ≤ d ∧
      0 < weighted mass (C a*X + C b*(1-X) + C c*(X*(1-X)))
        (intervalFactor l r * Q^2) := by
  obtain ⟨Q, qd, hx, hy, hz⟩ := h
  refine ⟨Q, qd, ?_⟩
  simp only [weighted_apply, add_mul, mul_assoc, map_add, mass_C_mul]
  simp only [mul_assoc] at hz
  rcases live with h | h | h
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)) (mul_nonneg hc hz.le)
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos h hy)) (mul_nonneg hc hz.le)
  · exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg ha hx.le) (mul_nonneg hb hy.le))
      (mul_pos h hz)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Weight a signed rule literally; the sign check belongs to the
new effective atoms, not to the old weights. -/
theorem ExactRule.weight_by
    {ι : Type*} {J : K[X] →ₗ[K] K} {s : Finset ι} {x μ : ι → K} {d m q : ℕ}
    (law : ExactRule J s x μ d) {H : K[X]} (Hd : H.natDegree ≤ q) (pay : q+m ≤ d) :
    ExactRule (weighted J H) s x (fun i => μ i * H.eval (x i)) m := by
  intro P Pd
  rw [weighted_apply, law _ ((natDegree_mul_le_of_le Hd Pd).trans pay)]
  simp only [eval_mul, mul_assoc]

/-- A witness is paid in the original rule with room for the inserted weight.
The returned mass is the actual effective atom required by propagation. -/
theorem ExactRule.exists_pos_of_threeBeta
    {ι : Type*} {s : Finset ι} {x μ : ι → K} {d m q : ℕ} (law : ExactRule mass s x μ d)
    {H : K[X]} (Hd : H.natDegree ≤ q) {a b c l r : K}
    (shape : H = C a*X + C b*(1-X) + C c*(X*(1-X)))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (live : 0 < a ∨ 0 < b ∨ 0 < c)
    (eff : ∀ i ∈ s, 0 ≤ μ i * H.eval (x i)) (lr : l ≤ r)
    (pay : q+(2+2*m) ≤ d) (witness : ThreeBetaIntervalWitness m l r) :
    ∃ i ∈ s, 0 < μ i * H.eval (x i) ∧ l < x i ∧ x i < r := by
  obtain ⟨Q, qd, pos⟩ := witness.positive_combination ha hb hc live
  have exactWeighted := law.weight_by Hd pay
  rw [← shape] at pos
  exact exactWeighted.exists_pos_in_interval_of_square lr
    (fun i hi => mul_nonneg (eff i hi) (sq_nonneg _))
    (natDegree_mul_le_of_le (natDegree_intervalFactor_le l r) (natDegree_pow_le_of_le 2 qd)) pos

end RKCert.ReviewedNative.FiniteGaussianNodalLift
