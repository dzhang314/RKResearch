module

public import RKCert.ReviewedNative.ConcaveIntervalWitness
public import RKCert.ReviewedNative.FilteredDonorBudget
public import RKCert.ReviewedNative.PaidDonorRule
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section

/-! One literal effective-weight successor for killed and sign-aligned
taps. The producer of the positive weighted-square test is separate. -/
namespace RKResearch.Certified.Graded

open RKResearch Polynomial
open RKCert.ReviewedNative.FiniteGaussianNodalLift
open RKCert.ReviewedNative.UnitBetaSquareMass
open scoped Matrix BigOperators

variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A : Matrix ι ι K} {b : ι → K} {D W : K[X]} {p k d m q : ℕ}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem filtered_row_next_apply (w : ℕ → ι → K)
    (step : ∀ t, w (t+1) = (w t ᵥ* A) * evalNodes A D) (k : ℕ) (j : ι) :
    w (k+1) j = ∑ i, w k i * (A i j * D.eval (nodes A j)) := by
  rw [step, Pi.mul_apply, evalNodes_apply, Matrix.vecMul_apply_eq_sum, Finset.sum_mul]
  simp only [mul_assoc]

/-- Only links leaving the retained set are killed; a geometric hit
must propagate under the actual effective matrix E. -/
theorem matrix_row_supported_nonneg {E : Matrix ι ι K} (w : ℕ → ι → K)
    (step : ∀ t, w (t+1) = w t ᵥ* E) (S : Finset ι)
    (initial : ∀ i, 0 ≤ w 0 i) (initial_off : ∀ i ∉ S, w 0 i = 0)
    (links : ∀ i ∈ S, ∀ j, 0 ≤ E i j)
    (cut : ∀ i ∈ S, ∀ j ∉ S, E i j = 0) (k : ℕ) :
    (∀ i, 0 ≤ w k i) ∧ (∀ i ∉ S, w k i = 0) := by
  classical
  induction k with
  | zero => exact ⟨initial, initial_off⟩
  | succ k ih =>
    constructor
    · intro j
      rw [step, Matrix.vecMul_apply_eq_sum]
      apply Finset.sum_nonneg
      intro i _
      by_cases hi : i ∈ S
      · exact mul_nonneg (ih.1 i) (links i hi j)
      · simp only [ih.2 i hi, zero_mul, le_refl]
    · intro j hj
      rw [step, Matrix.vecMul_apply_eq_sum]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ S
      · rw [cut i hi j hj, mul_zero]
      · rw [ih.2 i hi, zero_mul]

/-- Only departing links need vanish. Signs of rows outside the crop
are immaterial throughout the actual recursion. -/
theorem filtered_row_supported_nonneg (w : ℕ → ι → K)
    (step : ∀ t, w (t+1) = (w t ᵥ* A) * evalNodes A D) (S : Finset ι)
    (initial : ∀ i, 0 ≤ w 0 i) (initial_off : ∀ i ∉ S, w 0 i = 0)
    (links : ∀ i ∈ S, ∀ j, 0 ≤ A i j * D.eval (nodes A j))
    (cut : ∀ i ∈ S, ∀ j ∉ S, A i j * D.eval (nodes A j) = 0) (k : ℕ) :
    (∀ i, 0 ≤ w k i) ∧ (∀ i ∉ S, w k i = 0) :=
  matrix_row_supported_nonneg (E := targetClockAdvance A D) w
    (fun t => (step t).trans (targetClockAdvance_vecMul A D (w t)).symm)
    S initial initial_off
    (fun i hi j => by simpa only [targetClockAdvance_apply] using links i hi j)
    (fun i hi j hj => by simpa only [targetClockAdvance_apply] using cut i hi j hj) k

/-- The initial interval test costs only the degree of the one-time
mask and the ordinary degree-two interval factor. -/
theorem exists_initial_masked_clock
    (ho : HasOrder p A b) (Wd : W.natDegree ≤ m) (pay : m+3 ≤ p)
    (nn : ∀ i, 0 ≤ b i * W.eval (nodes A i))
    (pos : 0 < weighted mass W (intervalFactor (0 : K) 1)) :
    ∃ i, 0 < b i * W.eval (nodes A i) ∧ 0 < nodes A i ∧ nodes A i < 1 := by
  have smaller : HasOrder (m+2+1) A b := fun t ht => ho t (ht.trans pay)
  have law := (exactRule_mass_of_order smaller).weight_by (m := 2) Wd le_rfl
  obtain ⟨i, _, hi⟩ := law.exists_pos_in_interval_of_square (Q := 1) (l := 0) (r := 1) zero_le_one
    (fun i _ => by simpa only [eval_one, one_pow, mul_one] using nn i)
    (by simpa only [one_pow, mul_one] using natDegree_intervalFactor_le (0 : K) 1)
    (by simpa only [one_pow, mul_one] using pos)
  exact ⟨i, hi⟩

/-- These two replacements make the existing proof independent of
target-only masks: the stage's physical slice and the effective row
advance. No new exact-rule or clock-interval proof is used. -/
theorem donor_interval_successor_of_paid_matrix {E : Matrix ι ι K} {l r : K}
    (Dd : D.natDegree ≤ q) {w wNext : ι → K}
    (silent : zeroSpace A ((q+(2+2*d)+1)+(q+(2+2*d)+1)) ≤ (row w).ker)
    (entry : ∀ j, E i j = A i j * D.eval (nodes A j))
    (next : wNext = w ᵥ* E)
    (nonneg : ∀ j, 0 ≤ w j) (links : ∀ t j, 0 ≤ w t * E t j)
    (live : 0 < w i) (cp : 0 < nodes A i) (lr : l ≤ r)
    (witness : ∃ Q : K[X], Q.natDegree ≤ d ∧
      0 < weighted mass (D.comp (C (nodes A i)*X)) (intervalFactor l r * Q^2)) :
    ∃ j, 0 < E i j ∧ 0 < wNext j ∧
      l * nodes A i < nodes A j ∧ nodes A j < r * nodes A i := by
  obtain ⟨Q, Qd, pos⟩ := witness
  let H := D.comp (C (nodes A i)*X)
  have Hd : H.natDegree ≤ q := by
    change (D.comp (C (nodes A i)*X)).natDegree ≤ q
    rw [natDegree_comp, natDegree_C_mul_X _ cp.ne', mul_one]
    exact Dd
  have norm (j : ι) : H.eval (nodes A j / nodes A i) = D.eval (nodes A j) := by
    simp only [H, eval_comp, eval_mul, eval_X, eval_C, mul_div_cancel₀ _ cp.ne']
  have law := donor_exactRule_of_silent (d := q+(2+2*d)) silent nonneg live.ne' cp.ne'
  have weightedLaw := law.weight_by (m := 2+2*d) Hd le_rfl
  have eff (j : ι) : 0 ≤ (A i j / nodes A i) * H.eval (nodes A j / nodes A i) := by
    rw [norm, div_mul_eq_mul_div₀, ← entry j]
    exact div_nonneg (nonneg_of_mul_nonneg_right (links i j) live) cp.le
  obtain ⟨j, _, tap, lo, hi⟩ := weightedLaw.exists_pos_in_interval_of_square lr (Q := Q)
    (fun j _ => mul_nonneg (eff j) (sq_nonneg _))
    (natDegree_mul_le_of_le (natDegree_intervalFactor_le l r) (natDegree_pow_le_of_le 2 Qd)) pos
  rw [norm, div_mul_eq_mul_div₀, ← entry j] at tap
  have hit := (div_pos_iff_of_pos_right cp).mp tap
  refine ⟨j, hit, ?_, (lt_div_iff₀ cp).mp lo, (div_lt_iff₀ cp).mp hi⟩
  rw [next, Matrix.vecMul_apply_eq_sum]
  exact Finset.sum_pos' (fun t _ => links t j) ⟨i, Finset.mem_univ i, mul_pos live hit⟩

/-- The witness above the exact donor can come from either a target
square or a concave filter. The payment contains D only by degree. -/
theorem filtered_donor_interval_successor_of_weighted_square {i : ι} {l r : K}
    (ho : HasOrder p A b) (Wd : W.natDegree ≤ m) (Dd : D.natDegree ≤ q)
    (pay : m+k*(q+1)+2*(q+(2+2*d))+3 ≤ p)
    (w : ℕ → ι → K) (first : w 0 = b * evalNodes A W)
    (step : ∀ t, w (t+1) = (w t ᵥ* A) * evalNodes A D)
    (nonneg : ∀ j, 0 ≤ w k j)
    (links : ∀ t j, 0 ≤ w k t * (A t j * D.eval (nodes A j)))
    (live : 0 < w k i) (cp : 0 < nodes A i) (lr : l ≤ r)
    (witness : ∃ Q : K[X], Q.natDegree ≤ d ∧
      0 < weighted mass (D.comp (C (nodes A i)*X)) (intervalFactor l r * Q^2)) :
    ∃ j, 0 < A i j * D.eval (nodes A j) ∧ 0 < w (k+1) j ∧
      l * nodes A i < nodes A j ∧ nodes A j < r * nodes A i := by
  let E := targetClockAdvance A D
  have hit := donor_interval_successor_of_paid_matrix (E := E) (i := i) Dd
    (filtered_row_zeroSpace (k := k) ho Wd Dd w first step (by omega))
    (fun j => targetClockAdvance_apply A D i j)
    ((step k).trans (targetClockAdvance_vecMul A D (w k)).symm)
    nonneg (fun t j => by simpa only [E, targetClockAdvance_apply] using links t j)
    live cp lr witness
  simpa only [E, targetClockAdvance_apply] using hit

/-- Normalize the physical filter in its nonnegative Bernstein
coordinates, with all counted sources in the open unit interval. -/
theorem concave_comp_witness {l r x a b c : K}
    (witness : ThreeBetaIntervalWitness d l r) (x0 : 0 < x) (x1 : x < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (live : 0 < a ∨ 0 < b ∨ 0 < c) :
    ∃ Q : K[X], Q.natDegree ≤ d ∧
      0 < weighted mass ((C a*X + C b*(1-X) + C c*(X*(1-X))).comp (C x*X))
        (intervalFactor l r * Q^2) := by
  let t := a*x+b*(1-x)+c*(x*(1-x))
  have y0 : 0 < 1-x := sub_pos.mpr x1
  have r0 : 0 < x*(1-x) := mul_pos x0 y0
  have t0 : 0 < t := by
    rcases live with h | h | h
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (mul_pos h x0) (mul_nonneg hb y0.le)) (mul_nonneg hc r0.le)
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (mul_nonneg ha x0.le) (mul_pos h y0)) (mul_nonneg hc r0.le)
    · exact add_pos_of_nonneg_of_pos
        (add_nonneg (mul_nonneg ha x0.le) (mul_nonneg hb y0.le)) (mul_pos h r0)
  have eq : (C a*X + C b*(1-X) + C c*(X*(1-X))).comp (C x*X) =
      C t*X + C b*(1-X) + C (c*x^2)*(X*(1-X)) := by
    simp only [t, add_comp, mul_comp, sub_comp, X_comp, C_comp, one_comp,
      C_add, C_mul, C_sub, C_1, map_pow]
    ring
  rw [eq]
  exact witness.positive_combination t0.le hb (mul_nonneg hc (sq_nonneg x)) (Or.inl t0)

/-- Pay the filtered donor uniformly through the last donating depth.
The nonlinear product is expanded once; there is no case split on q. -/
theorem concave_packing_donor_budget {N : ℕ} (big : 2 ≤ N) (depth : k ≤ 2*N+1)
    (pay : m+(6+2*q)*N+3*q ≤ p) :
    m+k*(q+1)+2*(q+(2+2*(N-2)))+3 ≤ p := by
  have step := Nat.mul_le_mul_right (q+1) depth
  have eq : (2*N+1)*(q+1)+(4*N+2*q) = (6+2*q)*N+3*q+1 := by ring
  omega

end RKResearch.Certified.Graded
