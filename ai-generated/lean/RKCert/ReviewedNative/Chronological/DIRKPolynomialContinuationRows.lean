module

public import RKCert.ReviewedNative.Chronological.DIRKPolynomialContinuation
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega

public section

/-! # A row client for scalar DIRK polynomial continuation

The rows are the independent chronological profiles already retained by
compression. The read of the next primitive row uses its diagonal and
the taps into previous rows. No independence of the input columns is
required.
-/
namespace RKResearch.Certified.Graded.Chronological

open Module Polynomial
open scoped BigOperators Polynomial

variable {K : Type*} [Field K]

private theorem no_fit_of_independent_profiles {ι : Type*} {q : ℕ}
    (x v : ι → K) (r : Fin (q+2) → ι → K) (ind : LinearIndependent K r)
    (P : Fin (q+1) → K[X]) (bounds : ∀ i, (P i).natDegree ≤ q)
    (reads : ∀ i j, r i.castSucc j = (P i).eval (x j)*v j)
    (R : K[X]) (cap : R.natDegree ≤ q)
    (fit : ∀ j, r (Fin.last (q+1)) j = R.eval (x j)*v j) : False := by
  let V := degreeLT K (q+1)
  let E : V →ₗ[K] (ι → K) := (LinearMap.pi fun j => v j • Polynomial.leval (x j)).comp V.subtype
  have bounded (F : K[X]) (h : F.natDegree ≤ q) : F ∈ V :=
    mem_degreeLT.mpr ((degree_le_of_natDegree_le h).trans_lt (by exact_mod_cast Nat.lt_succ_self q))
  let models : Fin (q+2) → V := Fin.lastCases ⟨R, bounded R cap⟩ (fun i => ⟨P i, bounded _ (bounds i)⟩)
  have same : E ∘ models = r := by
    funext i j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simpa only [Function.comp_apply, E, models, Fin.lastCases_last, LinearMap.comp_apply,
        LinearMap.pi_apply, LinearMap.smul_apply, Submodule.subtype_apply, Polynomial.leval_apply,
        smul_eq_mul, mul_comm] using (fit j).symm
    · simpa only [Function.comp_apply, E, models, Fin.lastCases_castSucc, LinearMap.comp_apply,
        LinearMap.pi_apply, LinearMap.smul_apply, Submodule.subtype_apply, Polynomial.leval_apply,
        smul_eq_mul, mul_comm] using (reads k j).symm
  let e := degreeLTEquiv K (q+1)
  let : FiniteDimensional K V := FiniteDimensional.of_injective e.toLinearMap e.injective
  have tooMany := (LinearIndependent.of_comp E (same.symm ▸ ind)).fintype_card_le_finrank
  change Fintype.card (Fin (q+2)) ≤ finrank K V at tooMany
  have count : finrank K V = q+1 := e.finrank_eq.trans (by simp)
  rw [Fintype.card_fin, count] at tooMany
  omega

/-- The next independent compressed row continues the previous
degree-bounded row profiles. The primitive polynomial Q is computed
from the preceding taps, not supplied as an extra condition. -/
theorem polynomial_continuation_of_rows {m p q : ℕ}
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (pay : m+3 ≤ p)
    (v : Fin (m+2) → K) (r : Fin (q+2) → Fin (m+2) → K) (ind : LinearIndependent K r)
    (P : Fin (q+1) → K[X]) (bounds : ∀ i, (P i).natDegree ≤ q)
    (tap : Fin (q+1) → K) (y h t b γ δ : K)
    (S : Finset (Fin (m+1))) (size : q+2 < S.card)
    (live : ∀ i ∈ S, v i.succ ≠ 0) (zeroClock : y = 0 → t*b*(P 0).eval 0 ≠ 0) :
    let x (k : Fin (m+2)) : K := ((k.val+2 : ℕ) : K)
    let s := r (0 : Fin (q+1)).castSucc
    let z := r (Fin.last (q+1))
    (∀ (i : Fin (q+1)) (k : Fin (m+2)), r i.castSucc k = (P i).eval (x k)*v k) →
    (∀ k : Fin (m+2), x k*(h*z k+∑ j, tap j*r j.castSucc k) = y*z k-t*b*s k) →
    (∀ k : Fin (m+1), x k.castSucc*v k.castSucc = (γ+δ*x k.castSucc)*v k.succ) →
    (∀ k : Fin (m+1), z k.succ = y*z k.castSucc+b*(s k.succ-t*s k.castSucc)) →
    h = 0 ∧ y*δ = 1 ∧
      ∃ R : K[X], R.natDegree = q+1 ∧ (∀ k, z k = R.eval (x k)*v k) ∧
        X*(R-C b*(P 0)).comp (X+C 1) = (C γ+C δ*X)*(C y*R-C (t*b)*(P 0)) ∧
        (t*δ = 1 ∨ (P 0).degree < (q : WithBot ℕ) → γ/δ = ((q+1 : ℕ) : K)) := by
  dsimp only
  intro previous primitive model clock
  let x (k : Fin (m+2)) : K := ((k.val+2 : ℕ) : K)
  let s := r (0 : Fin (q+1)).castSucc
  let z := r (Fin.last (q+1))
  let L := P 0
  let Q : K[X] := ∑ j, C (tap j)*P j
  have qcap : Q.natDegree ≤ q := by
    dsimp only [Q]
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_le _ _).trans (bounds j)
  have first (k) : s k = L.eval (x k)*v k := previous 0 k
  have collect (k : Fin (m+2)) : (∑ j, tap j*r j.castSucc k) = Q.eval (x k)*v k := by
    simp only [Q, eval_finsetSum, eval_mul, eval_C, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [previous j k, mul_assoc]
  have row (k) : (C y-C h*X : K[X]).eval (x k)*z k =
      (C (t*b)*L+X*Q : K[X]).eval (x k)*v k := by
    have e : x k*(h*z k+∑ j, tap j*r j.castSucc k) = y*z k-t*b*s k := primitive k
    rw [collect k, first k] at e
    simp only [eval_sub, eval_C, eval_X, eval_mul, eval_add]
    linear_combination -e
  exact polynomial_continuation units pay L Q (bounds 0) qcap y h t b γ δ v z S size live zeroClock
    row model (fun k => by
      have c : z k.succ = y*z k.castSucc+b*(s k.succ-t*s k.castSucc) := clock k
      simpa only [first, mul_assoc, x] using c)
    (no_fit_of_independent_profiles x v r ind P bounds previous)

/-- The q=0 proportional-error opening with all clock errors zero.
A nonzero first clock makes every row sample of the first profile live.
Four sampled columns suffice: all three outgoing links are then paid. -/
private theorem exact_first_clock_no_second_row {m p : ℕ}
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (pay : m+3 ≤ p)
    (enough : 2 ≤ m) (r : Fin 2 → Fin (m+2) → K) (ind : LinearIndependent K r)
    (y h t b a : K) (tnz : t ≠ 0) (zeroClock : y = 0 → b ≠ 0) :
    let x (k : Fin (m+2)) : K := ((k.val+2 : ℕ) : K)
    let s := r 0
    let z := r (Fin.last 1)
    (∀ k : Fin (m+2), x k*(h*z k+a*s k) = y*z k-t*b*s k) →
    (∀ k : Fin (m+1), s k.succ = t*s k.castSucc) →
    (∀ k : Fin (m+1), z k.succ = y*z k.castSucc+b*(s k.succ-t*s k.castSucc)) →
    False := by
  dsimp only
  intro primitive exactClock clock
  let x (k : Fin (m+2)) : K := ((k.val+2 : ℕ) : K)
  let s := r 0
  let z := r (Fin.last 1)
  have geom (k : Fin (m+2)) : s k = t^k.val*s 0 := by
    induction k using Fin.induction with
    | zero => simp
    | succ k ih => rw [show s k.succ = t*s k.castSucc from exactClock k, ih,
        Fin.val_succ, Fin.val_castSucc, pow_succ', mul_assoc]
  have s₀ : s 0 ≠ 0 := by
    intro zero
    apply ind.ne_zero 0
    funext k
    rw [show r 0 k = s k from rfl, geom, zero, mul_zero]
    rfl
  have live (k : Fin (m+2)) : s k ≠ 0 := by
    rw [geom]
    exact mul_ne_zero (pow_ne_zero _ tnz) s₀
  have model (k : Fin (m+1)) : x k.castSucc*s k.castSucc =
      (0+t⁻¹*x k.castSucc)*s k.succ := by
    rw [zero_add, show s k.succ = t*s k.castSucc from exactClock k]
    calc
      _ = (t⁻¹*t)*(x k.castSucc*s k.castSucc) := by rw [inv_mul_cancel₀ tnz, one_mul]
      _ = _ := by ring
  let P : Fin 1 → K[X] := fun _ => 1
  let tap : Fin 1 → K := fun _ => a
  let S : Finset (Fin (m+1)) := Finset.univ
  have size : 0+2 < S.card := by
    simp only [S, Finset.card_univ, Fintype.card_fin]
    omega
  have previous (i : Fin 1) (k : Fin (m+2)) : r i.castSucc k = (P i).eval (x k)*s k := by
    rw [Fin.eq_zero i]
    simp [P, s]
  have raw (k : Fin (m+2)) : x k*(h*z k+∑ j : Fin 1, tap j*r j.castSucc k) =
      y*z k-t*b*s k := by
    simpa only [tap, Fin.sum_univ_one, s, Fin.castSucc_zero] using (show x k*(h*z k+a*s k) = y*z k-t*b*s k from primitive k)
  have result := polynomial_continuation_of_rows (q := 0) units pay s r ind P (fun i => by simp [P])
    tap y h t b 0 t⁻¹ S size (fun i _ => live i.succ)
    (fun yz => by simpa [P] using mul_ne_zero tnz (zeroClock yz)) previous raw model clock
  obtain ⟨_, _, _, _, _, _, ratio⟩ := result
  simpa using ratio (Or.inl (mul_inv_cancel₀ tnz))

end RKResearch.Certified.Graded.Chronological
