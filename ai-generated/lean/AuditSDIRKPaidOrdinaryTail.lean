module

import RKCert.ReviewedNative.TailMatrixReceipts
import RKCert.ReviewedNative.PaidHullMoments
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

open RKResearch FiniteRootedTree RKResearch.Certified.TwoDonorDense
  RKResearch.Certified.TwoOrderMomentTail RKResearch.Certified.ParametricNodalMoments
open scoped Matrix FiniteRootedTree

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private abbrev F := ZMod 13

private def seed : Matrix (Fin 1) (Fin 1) F := 1
private def seedWeights : Fin 1 → F := 1
private def times : Fin 3 → F := ![2,1,0]
private def weights : Fin 3 → F := ![1,5,8]
private def newBlock : Matrix (Fin 3) (Fin 3) F := !![1,0,0; 0,1,0; 3,1,1]
private def oldFeed : Matrix (Fin 3) (Fin 1) F := !![1; 0; 8]
private def G : Matrix (Fin 1) (Fin 2) F := !![1,-1]
private def H : Matrix (Fin 1) (Fin 2) F := 0

private theorem only_leaf (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ 1) : t = leaf := by
  cases t with
  | leaf => rfl
  | butcherProduct u v =>
    have s : ((u ◂ v).order : ℕ) = (u.order : ℕ)+(v.order : ℕ) := rfl
    have up := u.order.pos
    have vp := v.order.pos
    omega

private theorem seed_has_order : HasOrder 1 seed seedWeights := by
  intro t h
  rw [only_leaf t h]
  decide

private theorem matched_grid (j : ℕ) (pay : j<3) :
    read weights times j 1 = 1 / ((j+1 : ℕ) : F) := by
  have unit : ((j+1 : ℕ) : F) ≠ 0 :=
    natCast_ne_zero_of_paid_factorial (m:=3) (by decide : (Nat.factorial 3 : F) ≠ 0)
      (by omega) (by omega)
  apply (eq_div_iff unit).mpr
  have jmem : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases jmem with rfl | rfl | rfl
  all_goals
    simp only [RKResearch.Certified.TwoOrderMomentTail.read,row,dotProduct,Pi.mul_apply,Pi.pow_apply,Pi.one_apply,
      mul_one,Fin.sum_univ_three]
    decide

private theorem matched_old_feed (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ 1) :
    oldFeed *ᵥ normalized seed t + newBlock *ᵥ (times^((t.order : ℕ)-1)) =
      ((1 / (t.order : F)) : F) • times^(t.order : ℕ) := by
  rw [only_leaf t ht,normalized_leaf]
  change oldFeed *ᵥ (1 : Fin 1 → F) + newBlock *ᵥ (times^(1-1)) =
    ((1/(1:F)) : F) • times^1
  simp only [Nat.sub_self,pow_zero,pow_one,div_one,one_smul]
  funext i
  fin_cases i <;>
    simp only [Pi.add_apply,Matrix.mulVec,dotProduct,Pi.one_apply,mul_one,
      Fin.sum_univ_one,Fin.sum_univ_three] <;> decide

private theorem actual_G : momentRows 1 weights times * newBlock = G * momentRows 2 weights times := by
  ext i j
  fin_cases i
  fin_cases j <;>
    simp only [Matrix.mul_apply,momentRows,row,Pi.mul_apply,Pi.pow_apply,
      Fin.sum_univ_two,Fin.sum_univ_three] <;> decide

private theorem actual_H : momentRows 1 weights times * oldFeed = H * momentRows 2 seedWeights (clocks seed) := by
  ext i j
  fin_cases i
  fin_cases j
  simp only [Matrix.mul_apply,momentRows,row,Pi.mul_apply,Pi.pow_apply,
    Fin.sum_univ_two,Fin.sum_univ_three]
  decide

/-- Literal positive-characteristic ordinary order-three lift.
The weighted adjoint block is nonempty, so this exercises the
oversized-child branch of the shared paid induction. -/
private theorem zmod13_ordinary_reflected_lift :
    HasOrder 3 (tableau seed oldFeed newBlock) (Sum.elim 0 weights) := by
  have paid (m : ℕ) (positive : 0<m) (bound : m≤3) : (m : F) ≠ 0 :=
    natCast_ne_zero_of_paid_factorial (m:=3) (by decide : (Nat.factorial 3 : F) ≠ 0) positive bound
  have adj : GradedAdjoints 3 1 1 seed seedWeights oldFeed newBlock weights times := by
    refine ⟨G,H,?_,?_,adjoint_rows_from_matrices G H actual_G actual_H,?_⟩
    · intro i j out
      have hi := i.isLt
      have hj := j.isLt
      omega
    · intro i j _
      rfl
    · intro i m large small
      have i0 : i=0 := Fin.eq_zero i
      rw [i0] at small ⊢
      have m2 : m=2 := by have s : m+0+1≤3 := small; omega
      subst m
      change (2 : F) *
        ((∑ k : Fin 2, G 0 k * (1/((2+k.val : ℕ) : F))) +
         (∑ k : Fin 2, H 0 k * (1/((2+k.val : ℕ) : F)))) = 1/3
      rw [Fin.sum_univ_two,Fin.sum_univ_two]
      change (2 : F)*((1*(1/2)+(-1)*(1/3))+(0*(1/2)+0*(1/3)))=1/3
      have two : (2 : F) ≠ 0 := by decide
      have three : (3 : F) ≠ 0 := by decide
      field_simp [two,three]
      ring
  exact tail_hasOrder_of_paid_ranges paid (by decide) (by decide) seed_has_order
    matched_grid matched_old_feed adj

#check @tail_moments_of_paid_ranges
#check @tail_hasOrder_of_paid_ranges
#check @tail_moments_of_ranges
#check @tail_hasOrder_of_ranges
#check @zmod13_ordinary_reflected_lift

#print axioms low_pure_of_paid_casts
#print axioms normalized_output_eq_order_of_paid_casts
#print axioms tail_moments_of_paid_ranges
#print axioms tail_hasOrder_of_paid_ranges
#print axioms tail_hasOrder_of_ranges
#print axioms zmod13_ordinary_reflected_lift
