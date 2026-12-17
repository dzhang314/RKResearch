module

public import RKCert.ReviewedNative.ACWordDIRKUniform

import RKCert.ReviewedNative.GradedProducts
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Before two genuine defects can multiply, words already see all rooted columns -/

namespace RKResearch.Certified.Graded

open RKResearch FiniteRootedTree
open scoped FiniteRootedTree

variable {K : Type*} [Field K] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

private theorem clock_pow_mul_wordDefect {j : ℕ} {v : Fin s → K}
    (hv : v ∈ acWordZeroSpace A j) (n : ℕ) :
    (nodes A)^n * v ∈ acWordZeroSpace A (j+n) := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact diag_acWordZeroSpace A (j+n) ih

private theorem normTree_sub_clockPower_mem_acWordZeroSpace
    (ho : HasOrder p A b) {r : ℕ} (thin : ∀ k < r, acWordZeroSpace A k = ⊥)
    (t : FiniteRootedTree) (small : (t.order : ℕ)-1 < 2*r) (paid : (t.order : ℕ) ≤ p) :
    normTree A t - (nodes A)^((t.order : ℕ)-1) ∈ acWordZeroSpace A ((t.order : ℕ)-1) := by
  induction t with
  | leaf => simp [order]
  | butcherProduct t u it iu =>
    let a := (t.order : ℕ)-1
    let c := (u.order : ℕ)
    have pt := t.order.pos
    have pu := u.order.pos
    have g : (((t ◂ u).order : ℕ)-1) = a+c := by
      simp only [order, PNat.add_coe, a, c]
      omega
    rw [g] at small
    rw [g, show t ◂ u = t # (leaf ◂ u) from rfl, normTree_rootedSum]
    have left : normTree A t - (nodes A)^a ∈ acWordZeroSpace A a :=
      it (by dsimp [a] at *; omega)
        (by simp only [order, PNat.add_coe] at paid; omega)
    have right : normTree A (leaf ◂ u) - (nodes A)^c ∈ acWordZeroSpace A c := by
      let m := (u.order : ℕ)-1
      have mc : m+1 = c := by dsimp [m,c]; omega
      have up : (u.order : ℕ) ≤ p := by simp only [order, PNat.add_coe] at paid; omega
      have bp : m+1 ≤ p := mc.symm ▸ up
      have w : normTree A u - (nodes A)^m ∈ acWordZeroSpace A m :=
        iu (by dsimp [m,c] at *; omega) up
      have ho' : HasACWordOrder p A b := fun v _ => ho v
      have adv : mat A (normTree A u - (nodes A)^m) ∈ acWordZeroSpace A (m+1) :=
        mat_acWordZeroSpace ho' m bp w
      have d := monomialStageDefect_mem_acWordZeroSpace A m
      change ((m+1 : ℕ) : K) • mat A ((nodes A)^m) - (nodes A)^(m+1) ∈ _ at d
      rw [mc] at adv d
      have sum := (acWordZeroSpace A c).add_mem ((acWordZeroSpace A c).smul_mem (c : K) adv) d
      simp only [map_sub,smul_sub,sub_add_sub_cancel] at sum
      simpa only [normTree_unary] using sum
    by_cases ha : a < r
    · rw [thin a ha, Submodule.mem_bot] at left
      rw [sub_eq_zero.mp left, pow_add (nodes A) a c, ←mul_sub]
      simpa only [Nat.add_comm c a] using clock_pow_mul_wordDefect right a
    · have hc : c < r := by omega
      rw [thin c hc, Submodule.mem_bot] at right
      rw [sub_eq_zero.mp right, pow_add (nodes A) a c, ←sub_mul, mul_comm]
      exact clock_pow_mul_wordDefect left c

/-- Before twice the first possible nonzero word-pure grade, multiplying
two pures cannot produce another rooted direction: at least one factor
is its own homogeneous clock monomial. -/
theorem zeroSpace_eq_acWordZeroSpace_before_double (ho : HasOrder p A b) {r j : ℕ}
    (quiet : acWordZeroSpace A (r-1) = ⊥) (cut : j < 2*r) (pay : j+1 ≤ p) :
    zeroSpace A j = acWordZeroSpace A j := by
  have thin (k : ℕ) (hk : k < r) : acWordZeroSpace A k = ⊥ :=
    le_antisymm ((acWordZeroSpace_mono A (by omega : k ≤ r-1)).trans quiet.le) bot_le
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,u,eq,ht,rfl⟩
    have pt := t.order.pos
    let k := (t.order : ℕ)-1
    have hk : k ≤ j := by dsimp [k]; omega
    have left := normTree_sub_clockPower_mem_acWordZeroSpace ho thin t (hk.trans_lt cut) (ht.trans pay)
    have right := normTree_sub_clockPower_mem_acWordZeroSpace ho thin u
      (by rw [←eq]; exact hk.trans_lt cut) (by rw [←eq]; exact ht.trans pay)
    rw [←eq] at right
    have diff := (acWordZeroSpace A k).sub_mem left right
    rw [sub_sub_sub_cancel_right] at diff
    exact acWordZeroSpace_mono A hk diff
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,u,_,_,he,ht,rfl⟩
    exact normDiff_mem A t u he ht

/-- The raw numerical spaces agree in the same range, with forest
factorials cancelled by actual original order. -/
theorem treeSpace_eq_acWordSpace_before_double (ho : HasOrder p A b) {r j : ℕ}
    (quiet : acWordZeroSpace A (r-1) = ⊥) (cut : j < 2*r) (pay : j+1 ≤ p) :
    treeSpace A j = acWordSpace A j := by
  apply le_antisymm
  · rw [treeSpace_coeff_sup ho pay, zeroSpace_eq_acWordZeroSpace_before_double ho quiet cut pay]
    exact acWordMidpoint_le_wordSpace A le_rfl
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,_,ht,rfl⟩
    exact Φ_mem_treeSpace A t ht

end RKResearch.Certified.Graded
