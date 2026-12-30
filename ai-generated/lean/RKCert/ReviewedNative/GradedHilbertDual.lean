module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace RKResearch.Certified.GradedHilbert
open scoped BigOperators

/-- Rational (or real) tangents yield a rigorous upper bound on each
square-root objective term without computing the square root. -/
theorem sqrt_tangent {a r z : ℝ} (hz : z*z=a) (hr : 0 < r) :
    z ≤ (a / r + r) / 2 := by
  have h := sq_nonneg (z - r)
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
  have hh' : 2*z*r ≤ a+r*r := by nlinarith
  calc
    z*2 ≤ (a+r*r)/r := (le_div_iff₀ hr).2 (by nlinarith)
    _ = a/r+r := by field_simp

/-- A short exact lower certificate for a square root. -/
theorem sqrt_lower {a r z : ℝ} (hz : z*z=a) (hn : 0≤z) (_hr : 0≤r)
    (h : r*r≤a) : r≤z := by
  by_contra! hh
  nlinarith

variable {n m : ℕ}

/-- Trace pairing with an explicitly factored positive semidefinite
slack matrix.  The target need only satisfy the corresponding quadratic
inequalities; no matrix inverse or spectral calculation is used. -/
theorem dual_trace_bound
    (G Q : Fin n → Fin n → ℝ) (d : Fin n → ℝ) (U : Fin m → Fin n → ℝ)
    (w : Fin m→ℝ) (hw : ∀ k,0≤w k)
    (hq : ∀ k, 0 ≤ ∑ i, ∑ j, U k i * G i j * U k j)
    (hslack : ∀ i j, (if i=j then d i else 0) - Q i j = ∑ k, w k * (U k i * U k j)) :
    (∑ i, ∑ j, Q i j * G i j) ≤ ∑ i, d i * G i i := by
  have h : 0 ≤ ∑ k, w k * (∑ i, ∑ j, U k i * G i j * U k j) :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (hw k) (hq k))
  have he : (∑ k, w k * (∑ i, ∑ j, U k i * G i j * U k j)) =
      ∑ i, ∑ j, ((if i=j then d i else 0)-Q i j)*G i j := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [hslack,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he] at h
  simp only [sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul] at h
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, if i=j then d i*G i j else 0) =
      ∑ i : Fin n,d i*G i i := by
    apply Finset.sum_congr rfl
    intro i _
    simp [Finset.sum_ite_eq]
  rw [hdiag] at h
  linarith

/-- Combining exact tangents with a diagonal dual bound proves a
global bound on the square-root objective. -/
theorem sum_sqrt_dual_bound {l : ℕ}
    (a r z : Fin l → ℝ) (G Q : Fin n → Fin n → ℝ)
    (d g : Fin n → ℝ) (U : Fin m → Fin n → ℝ) (w : Fin m→ℝ) (c : ℝ)
    (hw : ∀ k,0≤w k)
    (hz : ∀ i,z i*z i=a i) (hr : ∀ i, 0 < r i)
    (hdiag : ∀ i, G i i=g i)
    (hform : (∑ i, (a i/r i+r i)/2) = c + ∑ i, ∑ j, Q i j*G i j)
    (hq : ∀ k, 0 ≤ ∑ i, ∑ j, U k i*G i j*U k j)
    (hslack : ∀ i j, (if i=j then d i else 0)-Q i j=∑ k,w k*(U k i*U k j)) :
    (∑ i,z i) ≤ c+∑ i,d i*g i := by
  calc
    (∑ i,z i) ≤ ∑ i,(a i/r i+r i)/2 :=
      Finset.sum_le_sum (fun i _ => sqrt_tangent (hz i) (hr i))
    _ = c+∑ i,∑ j,Q i j*G i j := hform
    _ ≤ c+∑ i,d i*G i i := by
      have hh := dual_trace_bound G Q d U w hw hq hslack
      linarith
    _ = _ := by simp only [hdiag]

#print axioms sqrt_tangent
#print axioms sqrt_lower
#print axioms dual_trace_bound
#print axioms sum_sqrt_dual_bound

end RKResearch.Certified.GradedHilbert
