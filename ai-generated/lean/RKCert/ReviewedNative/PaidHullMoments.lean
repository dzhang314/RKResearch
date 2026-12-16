module

public import RKCert.ReviewedNative.ParametricNodalMoments
public import RKCert.ReviewedNative.FiniteCauchy
public import Mathlib.Data.Nat.Factorial.Basic
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Paid shifted hull moments without an ordering hypothesis -/

namespace RKResearch.Certified.ParametricNodalMoments

open Polynomial
open scoped Polynomial Nat

variable {K : Type*} [Field K]

/-- Formal inverse-index moments. In positive characteristic an
unpaid inverse is only the field's total inverse; each theorem
using these moments states the actual denominator budget. -/
noncomputable def inverseIndexMass : K[X] →ₗ[K] K :=
  Polynomial.lsum fun n => LinearMap.mulLeft K (1 / ((n+1 : ℕ) : K))

theorem inverseIndexMass_X_pow (j : ℕ) :
    inverseIndexMass (X^j : K[X]) = 1 / ((j+1 : ℕ) : K) := by
  rw [← monomial_one_right_eq_X_pow, inverseIndexMass, Polynomial.lsum_apply,
    Polynomial.sum_monomial_index]
  · simp
  · simp

/-- The factorial guard pays each positive natural denominator in range. -/
theorem natCast_ne_zero_of_paid_factorial {m k : ℕ} (pay : (m.factorial : K) ≠ 0)
    (pos : 0<k) (size : k≤m) : (k : K) ≠ 0 := by
  obtain ⟨j,hj⟩ := Nat.dvd_factorial pos size
  intro dead
  apply pay
  rw [hj,Nat.cast_mul,dead,zero_mul]

private theorem natCast_inj_of_paid {m i j : ℕ}
    (pay : ∀ k, 0<k → k≤m → (k : K) ≠ 0) (hi : i≤m) (hj : j≤m)
    (same : (i : K) = (j : K)) : i=j := by
  by_contra diff
  rcases lt_or_gt_of_ne diff with lt | gt
  · exact pay (j-i) (by omega) (by omega) (by rw [Nat.cast_sub lt.le,same,sub_self])
  · exact pay (i-j) (by omega) (by omega) (by rw [Nat.cast_sub gt.le,same,sub_self])

/-- Paid shifted Hilbert kernel with no characteristic-zero
assumption. The final denominator is 2r+shift. -/
theorem paid_shiftedHilbert_kernel {r m : ℕ} (shift : ℕ) (positive : 0<shift)
    (width : 2*r+shift≤m) (pay : ∀ k, 0<k → k≤m → (k : K) ≠ 0)
    (v : Fin (r+1) → K)
    (test : ∀ i : Fin (r+1), (∑ j : Fin (r+1), v j / ((i.val+j.val+shift : ℕ) : K)) = 0) :
    v = 0 := by
  let x : Fin (r+1) → K := fun i => (i.val : K)
  let y : Fin (r+1) → K := fun j => ((j.val+shift : ℕ) : K)
  have hx : Function.Injective x := by
    intro i j eq
    have hi := i.isLt
    have hj := j.isLt
    exact Fin.ext (natCast_inj_of_paid pay (by omega) (by omega) eq)
  have hy : Function.Injective y := by
    intro i j eq
    have hi := i.isLt
    have hj := j.isLt
    have eq' : i.val+shift=j.val+shift := natCast_inj_of_paid pay (by omega) (by omega) eq
    exact Fin.ext (by omega)
  have cast (i j : Fin (r+1)) : x i+y j=((i.val+j.val+shift : ℕ) : K) := by
    simp only [x,y,Nat.cast_add,add_assoc]
  have pole (i j : Fin (r+1)) : x i+y j ≠ 0 := by
    rw [cast]
    have hi := i.isLt
    have hj := j.isLt
    exact pay _ (by omega) (by omega)
  funext i
  exact RKResearch.Certified.Graded.cauchy_kernel x y v hx hy pole
    (by simpa only [cast] using test) i

/-- A paid Hilbert block detects a nonzero fixed hull. The proof
uses the existing elementary Cauchy kernel, not positivity or a
characteristic-zero transfer. -/
theorem exists_paid_shift_ne_zero (I : K[X] →ₗ[K] K) {F : K[X]} (live : F ≠ 0)
    {m : ℕ} (width : 2*F.natDegree+1 ≤ m)
    (pay : ∀ k, 0<k → k≤m → (k : K) ≠ 0)
    (moments : ∀ k : ℕ, k+1≤m → I (X^k) = 1 / ((k+1 : ℕ) : K)) :
    ∃ j ≤ F.natDegree, I (F*X^j) ≠ 0 := by
  by_contra! none
  let d := F.natDegree
  have form : F = ∑ j : Fin (d+1), C (F.coeff j.val) * X^j.val := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => C (F.coeff j)*X^j)]
    exact F.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self _)
  have cost (i j : Fin (d+1)) : i.val+j.val+1≤m := by
    have hi := i.isLt
    have hj := j.isLt
    change 2*d+1≤m at width
    omega
  have test (i : Fin (d+1)) : ∑ j : Fin (d+1), F.coeff j.val / ((i.val+j.val+1 : ℕ) : K)=0 := by
    calc
      _ = I (F*X^i.val) := by
        rw [congrArg (fun P : K[X] => I (P*X^i.val)) form, Finset.sum_mul, map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_assoc, ← pow_add, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul,
          moments _ (by rw [Nat.add_comm j.val i.val]; exact cost i j), Nat.add_comm j.val i.val,
          one_div, div_eq_mul_inv]
      _ = 0 := none i.val (Nat.le_of_lt_succ i.isLt)
  have kernel := paid_shiftedHilbert_kernel 1 (by decide) width pay
    (fun j : Fin (d+1) => F.coeff j.val) test
  have top : F.coeff d = 0 := congrFun kernel (Fin.last d)
  exact live (leadingCoeff_eq_zero.mp (coeff_natDegree.symm.trans top))

/-- Actual squarefree hull gates over any field with the stated
integer payment. A fixed factor of degree d needs only its small
Hilbert block; the number of free labels must be at least d. -/
theorem hullMoment_ne_zero_of_paid {σ : Type*} [DecidableEq σ]
    (I : K[X] →ₗ[K] K) {F : K[X]} (live : F ≠ 0) (free : Finset σ)
    (size : F.natDegree ≤ free.card) {m : ℕ} (width : 2*F.natDegree+1≤m)
    (pay : ∀ k, 0<k → k≤m → (k : K) ≠ 0)
    (moments : ∀ k : ℕ, k+1≤m → I (X^k) = 1 / ((k+1 : ℕ) : K)) :
    hullMoment I F free ≠ 0 := by
  obtain ⟨j,small,paid⟩ := exists_paid_shift_ne_zero I live width pay moments
  exact hullMoment_ne_zero_of_shift I F free j (small.trans size) paid

/-- The same paid proof serves both a full terminal hull and every
literally erased cardinal-weight hull, without assuming the pins
lie in any particular order interval. -/
theorem paid_nodal_gate_live {κ σ : Type*} [DecidableEq σ] (pins : Finset κ)
    (u : κ → K) (free : Finset σ) (size : pins.card≤free.card)
    {p : ℕ} (width : 2*pins.card+1≤p) (pay : (p.factorial : K) ≠ 0) :
    hullMoment inverseIndexMass (Lagrange.nodal pins u) free ≠ 0 := by
  refine hullMoment_ne_zero_of_paid inverseIndexMass Lagrange.nodal_ne_zero free
    (by rwa [Lagrange.natDegree_nodal]) (by rwa [Lagrange.natDegree_nodal])
    (fun _ hk₀ hk => natCast_ne_zero_of_paid_factorial pay hk₀ hk) ?_
  intro k _
  exact inverseIndexMass_X_pow k

end RKResearch.Certified.ParametricNodalMoments
