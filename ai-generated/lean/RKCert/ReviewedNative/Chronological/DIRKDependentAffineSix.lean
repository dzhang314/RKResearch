module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import RKCert.ReviewedNative.ComplementaryMoments
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded.Chronological

variable {K : Type*} [Field K]

open scoped BigOperators Matrix

/-- Dependent affine factors localize the adjusted row and its head
profile to one index and its immediate successor. Both input counts
use this same support argument before their different exclusions. -/
theorem dependent_affine_head_support {m p : ℕ} (width : 4 ≤ m)
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (pay : m+3 ≤ p)
    (s z : Fin (m+2) → K) (ind : LinearIndependent K (Fin.cases s (fun _ : Fin 1 => z)))
    (t b x c e : K) (dependent : x*e+t*b*c = 0)
    (zeroClock : x = 0 → t*b ≠ 0)
    (noThree : ∀ j : Fin m, ¬
      (s j.castSucc.castSucc = 0 ∧ s j.succ.castSucc = 0 ∧ s j.succ.succ = 0))
    (row : ∀ j : Fin (m+2), (x-((j.val+2 : ℕ) : K)*c)*z j = (t*b+((j.val+2 : ℕ) : K)*e)*s j)
    (clock : ∀ j : Fin (m+1), z j.succ = x*z j.castSucc+b*(s j.succ-t*s j.castSucc)) :
    ∃ k : Fin (m+2), (∀ i : Fin (m+1), i.succ ≠ k → i.castSucc ≠ k → s i.succ = 0) ∧
      (∀ i : Fin (m+1), i.succ = k → s i.succ ≠ 0) ∧
      (∀ i : Fin (m+1), i.castSucc = k → s i.succ ≠ 0) := by
  let n (j : Fin (m+2)) : K := ((j.val+2 : ℕ) : K)
  have distinct : Function.Injective n := paid_natCast_injective units (fun j => j.val+2)
    (fun _ _ eq => Fin.ext (Nat.add_right_cancel eq)) (fun j => by have := j.isLt; omega)
  by_cases xz : x = 0
  · exfalso
    have tb := zeroClock xz
    have cp : t*b*c = 0 := by simpa only [xz, zero_mul, zero_add] using dependent
    have cz := (mul_eq_zero.mp cp).resolve_left tb
    have root (j : Fin (m+2)) (live : s j ≠ 0) : t*b+n j*e = 0 := by
      have eq : (x-n j*c)*z j = (t*b+n j*e)*s j := row j
      simp only [xz, cz, mul_zero, sub_self, zero_mul] at eq
      exact (mul_eq_zero.mp eq.symm).resolve_right live
    obtain ⟨i, iLeft, iLive⟩ : ∃ j : Fin (m+2), j.val < 3 ∧ s j ≠ 0 := by
      by_contra! all
      let j : Fin m := ⟨0,by omega⟩
      exact noThree j ⟨all j.castSucc.castSucc (by change 0 < 3; decide),
        all j.succ.castSucc (by change 1 < 3; decide), all j.succ.succ (by change 2 < 3; decide)⟩
    obtain ⟨j, jRight, jLive⟩ : ∃ j : Fin (m+2), 3 ≤ j.val ∧ s j ≠ 0 := by
      by_contra! all
      let j : Fin m := ⟨3,by omega⟩
      exact noThree j ⟨all j.castSucc.castSucc (by change 3 ≤ 3; decide),
        all j.succ.castSucc (by change 3 ≤ 4; decide), all j.succ.succ (by change 3 ≤ 5; decide)⟩
    have nd : n i - n j ≠ 0 := sub_ne_zero.mpr fun eq => by
      have he := congrArg (fun k : Fin (m+2) => k.val) (distinct eq)
      omega
    have ez : e = 0 := (mul_eq_zero.mp (show (n i-n j)*e = 0 by
      linear_combination root i iLive - root j jLive)).resolve_left nd
    exact tb (by simpa only [ez, mul_zero, add_zero] using root i iLive)
  · let ell := (t*b)/x
    have ell_mul : ell*x = t*b := div_mul_cancel₀ _ xz
    have e_eq : e = -ell*c := by
      apply mul_left_cancel₀ xz
      linear_combination dependent + c*ell_mul
    let d (j : Fin (m+2)) := z j - ell*s j
    have killed (j : Fin (m+2)) : (x-n j*c)*d j = 0 := by
      have eq : (x-n j*c)*z j = (t*b+n j*e)*s j := row j
      rw [e_eq] at eq
      dsimp only [d]
      linear_combination eq - s j*ell_mul
    obtain ⟨k, knz⟩ : ∃ k, d k ≠ 0 := by
      by_contra! all
      have zeq : z = ell • s := funext fun j => sub_eq_zero.mp (all j)
      apply (linearIndependent_iff_notMem_span.mp ind) 1
      change z ∈ Submodule.span K _
      rw [zeq]
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨0, by simp, rfl⟩
    have atRoot : x = n k*c := sub_eq_zero.mp ((mul_eq_zero.mp (killed k)).resolve_right knz)
    have cnz : c ≠ 0 := fun cz => xz (by simpa only [cz, mul_zero] using atRoot)
    have off (j : Fin (m+2)) (ne : j ≠ k) : d j = 0 := by
      apply (mul_eq_zero.mp (killed j)).resolve_left
      intro otherRoot
      exact ne (distinct (mul_right_cancel₀ cnz ((sub_eq_zero.mp otherRoot).symm.trans atRoot)))
    have link (i : Fin (m+1)) : d i.succ - x*d i.castSucc = (b-ell)*s i.succ := by
      dsimp only [d]
      linear_combination clock i + s i.castSucc*ell_mul
    have adjacent (i : Fin (m+1)) : i.castSucc ≠ i.succ := by
      intro eq
      have ev := congrArg (fun j : Fin (m+2) => j.val) eq
      simp only [Fin.val_castSucc, Fin.val_succ] at ev
      omega
    have β : b-ell ≠ 0 := by
      intro zero
      cases k using Fin.cases with
      | zero =>
        have eq := link 0
        have dz := off (0 : Fin (m+1)).succ (by simp)
        rw [dz, zero, zero_mul, zero_sub] at eq
        exact mul_ne_zero xz knz (neg_eq_zero.mp eq)
      | succ i =>
        have eq := link i
        rw [off _ (adjacent i), zero, zero_mul, mul_zero, sub_zero] at eq
        exact knz eq
    have absent (i : Fin (m+1)) (hj : i.succ ≠ k) (hi : i.castSucc ≠ k) : s i.succ = 0 := by
      have eq := link i
      rw [off _ hj, off _ hi, mul_zero, sub_zero] at eq
      exact (mul_eq_zero.mp eq.symm).resolve_left β
    have enters (i : Fin (m+1)) (eqk : i.succ = k) : s i.succ ≠ 0 := by
      intro zero
      have eq := link i
      have hprev : i.castSucc ≠ k := fun r => adjacent i (r.trans eqk.symm)
      rw [off _ hprev, zero, eqk, mul_zero, sub_zero, mul_zero] at eq
      exact knz eq
    have leaves (i : Fin (m+1)) (eqk : i.castSucc = k) : s i.succ ≠ 0 := by
      intro zero
      have eq := link i
      have hnext : i.succ ≠ k := fun r => adjacent i (eqk.trans r.symm)
      rw [off _ hnext, eqk, zero, mul_zero, zero_sub] at eq
      exact mul_ne_zero xz knz (neg_eq_zero.mp eq)
    exact ⟨k,absent,enters,leaves⟩

/-- The dependent affine factors in the six-input row pair leave only
the two supports needed for the final minor. In the first alternative
the adjusted second row is at physical slot 3, in the second at slot 4.
The displayed indices for s are zero based. -/
private theorem dependent_affine_six_exceptions {p : ℕ}
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (pay : 7 ≤ p)
    (s z : Fin 6 → K) (ind : LinearIndependent K (Fin.cases s (fun _ : Fin 1 => z)))
    (t b x c e : K) (dependent : x*e+t*b*c = 0)
    (zeroClock : x = 0 → t*b ≠ 0)
    (noThree : ∀ j : Fin 4, ¬
      (s j.castSucc.castSucc = 0 ∧ s j.succ.castSucc = 0 ∧ s j.succ.succ = 0))
    (row : ∀ j : Fin 6, (x-((j.val+2 : ℕ) : K)*c)*z j = (t*b+((j.val+2 : ℕ) : K)*e)*s j)
    (clock : ∀ j : Fin 5, z j.succ = x*z j.castSucc+b*(s j.succ-t*s j.castSucc)) :
    (s 1 = 0 ∧ s 4 = 0 ∧ s 5 = 0 ∧ s 2 ≠ 0 ∧ s 3 ≠ 0) ∨
      (s 1 = 0 ∧ s 2 = 0 ∧ s 5 = 0 ∧ s 0 ≠ 0 ∧ s 3 ≠ 0 ∧ s 4 ≠ 0) := by
  obtain ⟨k,absent,enters,leaves⟩ :=
    dependent_affine_head_support (m:=4) (by decide) units pay s z ind t b x c e dependent
      zeroClock noThree row clock
  fin_cases k
  · exact False.elim (noThree 2 ⟨absent 1 (by decide) (by decide),
      absent 2 (by decide) (by decide), absent 3 (by decide) (by decide)⟩)
  · exact False.elim (noThree 3 ⟨absent 2 (by decide) (by decide),
      absent 3 (by decide) (by decide), absent 4 (by decide) (by decide)⟩)
  · exact Or.inl ⟨absent 0 (by decide) (by decide), absent 3 (by decide) (by decide),
      absent 4 (by decide) (by decide), enters 1 rfl, leaves 2 rfl⟩
  · have s₁ := absent 0 (by decide) (by decide)
    have s₂ := absent 1 (by decide) (by decide)
    exact Or.inr ⟨s₁, s₂, absent 4 (by decide) (by decide),
      fun hz => noThree 0 ⟨hz, s₁, s₂⟩, enters 2 rfl, leaves 3 rfl⟩
  · exact False.elim (noThree 1 ⟨absent 0 (by decide) (by decide),
      absent 1 (by decide) (by decide), absent 2 (by decide) (by decide)⟩)
  · exact False.elim (noThree 1 ⟨absent 0 (by decide) (by decide),
      absent 1 (by decide) (by decide), absent 2 (by decide) (by decide)⟩)

private theorem det_one_entry_row {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (i : Fin (n+1)) (zeros : ∀ j ≠ 0, A i j = 0) :
    A.det = (-1 : K)^i.val*A i 0*(A.submatrix i.succAbove Fin.succ).det := by
  rw [Matrix.det_succ_row A i, Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, add_zero, Fin.succAbove_zero]
  · intro j _ ne
    rw [zeros j ne, mul_zero, zero_mul]
  · simp

private def sixMinor (s : Fin 6 → K) (t : K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i =>
    ![s i.succ.castSucc-t*s i.castSucc.castSucc,
      s i.succ.castSucc/((i.val+2 : ℕ) : K),
      s i.succ.succ/((i.val+3 : ℕ) : K),
      s i.succ.succ/(((i.val+2)*(i.val+3) : ℕ) : K)]

private theorem third_support_minor {s : Fin 6 → K} (t : K)
    (h₂ : s 1 = 0) (h₅ : s 4 = 0) (h₆ : s 5 = 0)
    (two : (2 : K) ≠ 0) (three : (3 : K) ≠ 0) :
    (sixMinor s t).det = -(s 2*(s 3)^3*t)/288 := by
  have hz (j : Fin 4) (ne : j ≠ 0) : sixMinor s t (Fin.last 3) j = 0 := by
    fin_cases j <;> simp_all [sixMinor, Matrix.of_apply]
  rw [det_one_entry_row _ (Fin.last 3) hz, Fin.succAbove_last, Matrix.det_fin_three]
  norm_num [sixMinor, Matrix.submatrix_apply, h₂, h₅, h₆]
  rw [show (4 : K) = 2^2 by norm_num, show (6 : K) = 2*3 by norm_num,
    show (12 : K) = 2^2*3 by norm_num, show (288 : K) = 2^5*3^2 by norm_num]
  field_simp [two, three]
  ring


private theorem fourth_support_minor {s : Fin 6 → K} (t : K)
    (h₂ : s 1 = 0) (h₃ : s 2 = 0) (h₆ : s 5 = 0)
    (two : (2 : K) ≠ 0) (three : (3 : K) ≠ 0) (five : (5 : K) ≠ 0) :
    (sixMinor s t).det = s 0*s 3*(s 4)^2*t/1200 := by
  have hz (j : Fin 4) (ne : j ≠ 0) : sixMinor s t 0 j = 0 := by
    fin_cases j <;> simp_all [sixMinor, Matrix.of_apply]
  rw [det_one_entry_row _ 0 hz, Fin.succAbove_zero, Matrix.det_fin_three]
  norm_num [sixMinor, Matrix.submatrix_apply, h₂, h₃, h₆]
  rw [show (4 : K) = 2^2 by norm_num, show (12 : K) = 2^2*3 by norm_num,
    show (20 : K) = 2^2*5 by norm_num, show (1200 : K) = 2^4*3*5^2 by norm_num]
  field_simp [two, three, five]
  ring

/-- The dependent affine-factor branch of the six-input DIRK opening.
The last hypothesis is the literal four by four minor from the
two-grade residual rank argument. No claim about acquiring that
singular minor from a tableau is made here. -/
theorem dependent_affine_six_impossible {p : ℕ}
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (pay : 7 ≤ p)
    (s z : Fin 6 → K) (ind : LinearIndependent K (Fin.cases s (fun _ : Fin 1 => z)))
    (t b x c e : K) (dependent : x*e+t*b*c = 0)
    (zeroClock : x = 0 → t*b ≠ 0)
    (noThree : ∀ j : Fin 4, ¬
      (s j.castSucc.castSucc = 0 ∧ s j.succ.castSucc = 0 ∧ s j.succ.succ = 0))
    (noPairAtZero : t = 0 → ∀ j : Fin 5, ¬ (s j.castSucc = 0 ∧ s j.succ = 0))
    (row : ∀ j : Fin 6, (x-((j.val+2 : ℕ) : K)*c)*z j = (t*b+((j.val+2 : ℕ) : K)*e)*s j)
    (clock : ∀ j : Fin 5, z j.succ = x*z j.castSucc+b*(s j.succ-t*s j.castSucc)) :
    let M : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i =>
      ![s i.succ.castSucc-t*s i.castSucc.castSucc,
        s i.succ.castSucc/((i.val+2 : ℕ) : K),
        s i.succ.succ/((i.val+3 : ℕ) : K),
        s i.succ.succ/(((i.val+2)*(i.val+3) : ℕ) : K)]
    M.det = 0 → False := by
  change (sixMinor s t).det = 0 → False
  intro singular
  have two : (2 : K) ≠ 0 := units 2 (by decide) (by omega)
  have three : (3 : K) ≠ 0 := units 3 (by decide) (by omega)
  rcases dependent_affine_six_exceptions units pay s z ind t b x c e dependent zeroClock noThree row clock
    with ⟨h₂, h₅, h₆, cLive, eLive⟩ | ⟨h₂, h₃, h₆, aLive, cLive, eLive⟩
  · have den : (288 : K) ≠ 0 := by
      rw [show (288 : K) = 2^5*3^2 by norm_num]
      exact mul_ne_zero (pow_ne_zero _ two) (pow_ne_zero _ three)
    have tz : t = 0 := by
      by_contra tnz
      rw [third_support_minor t h₂ h₅ h₆ two three] at singular
      exact div_ne_zero (neg_ne_zero.mpr
        (mul_ne_zero (mul_ne_zero cLive (pow_ne_zero _ eLive)) tnz)) den singular
    exact noPairAtZero tz 4 ⟨h₅,h₆⟩
  · have five : (5 : K) ≠ 0 := units 5 (by decide) (by omega)
    have den : (1200 : K) ≠ 0 := by
      rw [show (1200 : K) = 2^4*3*5^2 by norm_num]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ two) three) (pow_ne_zero _ five)
    have tz : t = 0 := by
      by_contra tnz
      rw [fourth_support_minor t h₂ h₃ h₆ two three five] at singular
      exact div_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero aLive cLive) (pow_ne_zero _ eLive)) tnz) den singular
    exact noPairAtZero tz 1 ⟨h₂,h₃⟩

/-- The seven-input dependent case needs no minor. The only support
not already excluded by the zero triples leaves the two specified
disjoint exact clock links, excluded by the causal bank. -/
theorem dependent_affine_seven_impossible {p : ℕ}
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (pay : 8 ≤ p)
    (s z : Fin 7 → K) (ind : LinearIndependent K (Fin.cases s (fun _ : Fin 1 => z)))
    (t b x c e : K) (dependent : x*e+t*b*c = 0)
    (zeroClock : x = 0 → t*b ≠ 0)
    (noThree : ∀ j : Fin 5, ¬
      (s j.castSucc.castSucc = 0 ∧ s j.succ.castSucc = 0 ∧ s j.succ.succ = 0))
    (noTwo : ¬ (s 1 = 0 ∧ s 2 = 0 ∧ s 5 = 0 ∧ s 6 = 0))
    (row : ∀ j : Fin 7, (x-((j.val+2 : ℕ) : K)*c)*z j = (t*b+((j.val+2 : ℕ) : K)*e)*s j)
    (clock : ∀ j : Fin 6, z j.succ = x*z j.castSucc+b*(s j.succ-t*s j.castSucc)) : False := by
  obtain ⟨k,absent,_,_⟩ :=
    dependent_affine_head_support (m:=5) (by decide) units pay s z ind t b x c e dependent
      zeroClock noThree row clock
  fin_cases k
  · exact noThree 2 ⟨absent 1 (by decide) (by decide),
      absent 2 (by decide) (by decide), absent 3 (by decide) (by decide)⟩
  · exact noThree 3 ⟨absent 2 (by decide) (by decide),
      absent 3 (by decide) (by decide), absent 4 (by decide) (by decide)⟩
  · exact noThree 4 ⟨absent 3 (by decide) (by decide),
      absent 4 (by decide) (by decide), absent 5 (by decide) (by decide)⟩
  · exact noTwo ⟨absent 0 (by decide) (by decide), absent 1 (by decide) (by decide),
      absent 4 (by decide) (by decide), absent 5 (by decide) (by decide)⟩
  · exact noThree 1 ⟨absent 0 (by decide) (by decide),
      absent 1 (by decide) (by decide), absent 2 (by decide) (by decide)⟩
  · exact noThree 1 ⟨absent 0 (by decide) (by decide),
      absent 1 (by decide) (by decide), absent 2 (by decide) (by decide)⟩
  · exact noThree 1 ⟨absent 0 (by decide) (by decide),
      absent 1 (by decide) (by decide), absent 2 (by decide) (by decide)⟩

end RKResearch.Certified.Graded.Chronological
