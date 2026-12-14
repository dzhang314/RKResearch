module

public import RKCert.ReviewedNative.FiniteGaussianNodalLift
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Two roots give a rationally transportable interval square. -/
namespace RKCert.ReviewedNative.FiniteGaussianNodalLift

open Polynomial

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Positive exactly between its two ordered endpoints. -/
noncomputable def intervalFactor (l r : K) : K[X] := (X - C l) * (C r - X)

/-- A literal inner null square gains positive mass on an outer interval.
Neither a Gaussian quadrature nor distinct quadrature nodes are inputs. -/
theorem interval_square_pos_of_inner_zero
    (J : K[X] →ₗ[K] K) (square : ∀ P : K[X], P ≠ 0 → 0 < J (P^2))
    {l u v r : K} (lu : l < u) (uv : u < v) (vr : v < r)
    {Q : K[X]} (Qnz : Q ≠ 0) (zero : J (intervalFactor u v * Q^2) = 0) :
    0 < J (intervalFactor l r * Q^2) := by
  let U : K[X] := X - C u
  let V : K[X] := C v - X
  have lin (x : K) (P : K[X]) : J (C x * P) = x * J P := by
    simpa only [Polynomial.smul_eq_C_mul, smul_eq_mul] using J.map_smul x P
  have nn (P : K[X]) : 0 ≤ J (P^2) := by
    by_cases hz : P = 0
    · simp [hz]
    · exact (square P hz).le
  have sum : U + V = C (v-u) := by
    simp only [U, V, C_sub]
    ring
  have zero' : J (U*V*Q^2) = 0 := zero
  have arm {A B : K[X]} (hadd : A + B = C (v-u)) (hz : J (A*B*Q^2) = 0) :
      0 ≤ J (A*Q^2) := by
    have eq : C (v-u) * (A*Q^2) = (A*Q)^2 + A*B*Q^2 := by
      rw [← hadd]
      ring
    have h : 0 ≤ (v-u) * J (A*Q^2) := by
      rw [← lin, eq, map_add, hz, add_zero]
      exact nn _
    exact nonneg_of_mul_nonneg_right h (sub_pos.mpr uv)
  have ul := arm sum zero'
  have vl := arm (A:=V) (B:=U) (by rw [add_comm]; exact sum)
    (by rw [mul_comm V U]; exact zero')
  have changeFactor :
      intervalFactor l r * Q^2 = U*V*Q^2 + C (r-v)*(U*Q^2) +
        C (u-l)*(V*Q^2) + C ((u-l)*(r-v))*Q^2 := by
    simp only [intervalFactor, U, V, C_mul, C_sub]
    ring
  rw [changeFactor]
  simp only [map_add, lin, zero', zero_add]
  exact add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg (sub_nonneg.mpr vr.le) ul)
      (mul_nonneg (sub_nonneg.mpr lu.le) vl))
    (mul_pos (mul_pos (sub_pos.mpr lu) (sub_pos.mpr vr)) (square Q Qnz))

/-- Two roots of the same orthogonal polynomial suffice. The rest of
its roots need not be known, real, or separated. The endpoint factors
stay fixed (e.g. rational), so only the witness coefficients are mapped. -/
theorem exists_interval_square_of_two_roots
    (J : K[X] →ₗ[K] K) (square : ∀ P : K[X], P ≠ 0 → 0 < J (P^2))
    {L : K[X]} (Lnz : L ≠ 0) {n : ℕ} (deg : L.natDegree ≤ n)
    (orth : ∀ P : K[X], P.natDegree < n → J (L * P) = 0)
    {l u v r : K} (lu : l < u) (uv : u < v) (vr : v < r)
    (hu : L.IsRoot u) (hv : L.IsRoot v) :
    ∃ Q : K[X], Q.natDegree ≤ n-2 ∧ 0 < J (intervalFactor l r * Q^2) := by
  obtain ⟨R,hR⟩ := dvd_iff_isRoot.mpr hu
  have hvR : R.IsRoot v := by
    have h : ((X-C u)*R).IsRoot v := by rwa [← hR]
    exact (root_mul.mp h).resolve_left (fun hz => uv.ne (root_X_sub_C.mp hz))
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr hvR
  have fact : L = (X-C u)*(X-C v)*Q := by rw [hR,hQ,mul_assoc]
  have Qnz : Q ≠ 0 := fun hz => Lnz (by rw [fact,hz,mul_zero])
  have dQ : L.natDegree = 2 + Q.natDegree := by
    rw [fact,natDegree_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) Qnz,
      natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),natDegree_X_sub_C,natDegree_X_sub_C]
  have horth := orth Q (by omega)
  have hz : J (intervalFactor u v * Q^2) = 0 := by
    have eq : intervalFactor u v * Q^2 = -(L * Q) := by
      rw [fact, intervalFactor]
      ring
    rw [eq,map_neg,horth,neg_zero]
  exact ⟨Q, by omega, interval_square_pos_of_inner_zero J square lu uv vr Qnz hz⟩

/-- A positive paid interval-square test has a positive-weight node in
the interval. The effective mass condition admits a mask that vanishes
at negative atoms; repeated nodes need not be grouped. -/
theorem ExactRule.exists_pos_in_interval_of_square
    {ι : Type*} {J : K[X] →ₗ[K] K} {s : Finset ι} {x μ : ι → K} {d : ℕ}
    (law : ExactRule J s x μ d) {l r : K} (lr : l ≤ r) {Q : K[X]}
    (eff : ∀ i ∈ s, 0 ≤ μ i * (Q.eval (x i))^2)
    (pay : (intervalFactor l r * Q^2).natDegree ≤ d)
    (pos : 0 < J (intervalFactor l r * Q^2)) :
    ∃ i ∈ s, 0 < μ i ∧ l < x i ∧ x i < r := by
  have live : ∃ i ∈ s, 0 < μ i * (intervalFactor l r * Q^2).eval (x i) := by
    by_contra no
    rw [law _ pay] at pos
    exact not_lt_of_ge (Finset.sum_nonpos fun i hi =>
      le_of_not_gt fun signed => no ⟨i, hi, signed⟩) pos
  obtain ⟨i, hi, hp⟩ := live
  have term :
      μ i * (intervalFactor l r * Q^2).eval (x i) =
        (μ i * (Q.eval (x i))^2) * ((x i-l) * (r-x i)) := by
    simp only [intervalFactor, eval_mul, eval_sub, eval_C, eval_X, eval_pow]
    ac_rfl
  rw [term] at hp
  have interval := pos_of_mul_pos_right hp (eff i hi)
  have weight : 0 < μ i :=
    pos_of_mul_pos_left (pos_of_mul_pos_left hp interval.le) (sq_nonneg _)
  rcases mul_pos_iff.mp interval with ⟨left, right⟩ | ⟨left, right⟩
  · exact ⟨i, hi, weight, sub_pos.mp left, sub_pos.mp right⟩
  · exact ((not_lt_of_ge lr) ((sub_neg.mp right).trans (sub_neg.mp left))).elim

end RKCert.ReviewedNative.FiniteGaussianNodalLift
