module

public import RKCert.ReviewedNative.DIRK11D360Polynomial
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! An actual real zero of the characteristic-zero clock polynomial,
using exact signed rational endpoint evaluations, not floating point. -/
namespace RKResearch.Certified.Graded.DualMoment11.D360

open Polynomial
open scoped Polynomial

/-- Exact integer homogeneous evaluation, with a positive power of the
denominator kept outside every real comparison. -/
def intEval (n d : ℤ) : ℤ :=
  ∑ j : Fin 361, integerCoefficients[j.val]! * n^(j:ℕ) * d^(360-(j:ℕ))

noncomputable def left : ℝ := (4:ℝ)/9
noncomputable def right : ℝ := (5:ℝ)/11

noncomputable def realD : ℝ[X] := D.map (Int.castRingHom ℝ)

private theorem nodeSum (n : ℕ) (c : Fin n → ℤ) (x : ℝ) :
    ((ofFn n c).map (Int.castRingHom ℝ)).eval x =
      ∑ j : Fin n, (c j : ℝ)*x^(j:ℕ) := by
  rw [ofFn_eq_sum_monomial]
  rw [Polynomial.map_sum,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.map_monomial,eval_monomial]
  rfl

theorem scaled_eval (n d : ℤ) (hd : d≠0) :
    realD.eval ((n:ℝ)/(d:ℝ)) * (d:ℝ)^360 = (intEval n d : ℝ) := by
  have h : (d:ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
  rw [realD,D,nodeSum,Finset.sum_mul,intEval,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  have e : (360-(j:ℕ)) + (j:ℕ)=360 := by have := j.isLt; omega
  conv_lhs => rw [← e, pow_add, div_pow]
  field_simp
  push_cast
  rfl

theorem left_sign : 0 < realD.eval left := by
  have h : 0 < intEval 4 9 := by decide +kernel
  have hp : 0 < (intEval 4 9 : ℝ) := Int.cast_pos.mpr h
  rw [← scaled_eval 4 9 (by decide)] at hp
  change 0 < realD.eval left * (9:ℝ)^360 at hp
  exact pos_of_mul_pos_left hp (by positivity)

theorem right_sign : realD.eval right < 0 := by
  have h : intEval 5 11 < 0 := by decide +kernel
  have hp : (intEval 5 11 : ℝ)<0 := Int.cast_lt_zero.mpr h
  rw [← scaled_eval 5 11 (by decide)] at hp
  change realD.eval right * (11:ℝ)^360 < 0 at hp
  exact neg_of_mul_neg_left hp (by positivity)

theorem exists_real_clock : ∃ z∈Set.Ioo left right, realD.eval z=0 := by
  have hlr : left < right := by norm_num [left,right]
  have cont : Continuous (fun x => realD.eval x) := realD.continuous
  obtain ⟨z,hz,hval⟩ := intermediate_value_Icc' hlr.le cont.continuousOn
    (show (0:ℝ) ∈ Set.Icc (realD.eval right) (realD.eval left) from
      ⟨right_sign.le,left_sign.le⟩)
  refine ⟨z,⟨lt_of_le_of_ne hz.1 ?_,lt_of_le_of_ne hz.2 ?_⟩,hval⟩
  · intro h; rw [← h] at hval; exact left_sign.ne' hval
  · intro h; rw [h] at hval; exact right_sign.ne hval

end RKResearch.Certified.Graded.DualMoment11.D360

#print axioms RKResearch.Certified.Graded.DualMoment11.D360.exists_real_clock
