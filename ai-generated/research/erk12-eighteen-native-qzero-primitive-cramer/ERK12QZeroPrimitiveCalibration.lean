module
public import ERK12QZeroRoundedRealSound
public import ERK12WeightXOneMinusXFixedFive
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.QZeroSquare

open Polynomial CardinalPair
open scoped BigOperators
noncomputable section

theorem real_power_eq (x : ℝ) (n : ℕ) : power realOps x n=x^n := by
  induction n with
  | zero => norm_num [power,realOps]
  | succ n ih =>
    change x*power realOps x n=x^(n+1)
    rw [ih,pow_succ']

private theorem real_sum_append (A B : List ℝ) :
    sum realOps (A++B)=sum realOps A+sum realOps B := by
  induction A with
  | nil => simp [sum,realOps]
  | cons h A ih =>
    change h+sum realOps (A++B)=(h+sum realOps A)+sum realOps B
    rw [ih,add_assoc]

theorem real_sum_range (f : ℕ → ℝ) (n : ℕ) :
    sum realOps ((List.range n).map f)=∑ i∈Finset.range n,f i := by
  induction n with
  | zero => simp [sum,realOps]
  | succ n ih =>
    rw [List.range_succ,List.map_append,real_sum_append,ih,Finset.sum_range_succ]
    simp [sum,realOps]

/-- The ordinary primitive is concretely scaled by 420 in the portable
program. All exponents paid here are 0 through 6, a literal guard. -/
theorem real_j420_eq (x : ℝ) (j : ℕ) (bound : j ≤ 6) :
    j420 realOps x j=420*(x^(j+1)/((j+1:ℕ):ℝ)) := by
  unfold j420
  rw [real_power_eq]
  interval_cases j <;> norm_num [realOps] <;> ring

/-- Read a primitive of a scalar polynomial multiplied by a literal
clock power, with exactly the same integer scales as the interval tape. -/
theorem real_shifted_primitive_coeffs {P : ℝ[X]} {n k : ℕ} (degree : P.natDegree < n)
    (size : n+k ≤ 7) (x : ℝ) :
    (∑ j∈Finset.range n,P.coeff j*j420 realOps x (j+k))=
      420*(primitive (X^k*P)).eval x := by
  conv_rhs => rw [P.as_sum_range' n degree]
  rw [Finset.mul_sum,map_sum,eval_finsetSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have jlt := Finset.mem_range.mp hj
  rw [real_j420_eq x (j+k) (by omega),X_pow_mul_monomial,primitive_monomial,eval_monomial]
  ring

theorem eval5_actual_coeffs {P : ℝ[X]} (degree : P.natDegree ≤ 4) (x : ℝ) :
    eval5 realOps P.coeff x=P.eval x := by
  unfold eval5
  rw [real_sum_range]
  change (∑ j∈Finset.range 5,P.coeff j*power realOps x j)=P.eval x
  simp_rw [real_power_eq]
  conv_rhs => rw [P.as_sum_range' 5 (by omega)]
  simp only [eval_finsetSum,eval_monomial]

theorem primitiveX5_actual_coeffs {P : ℝ[X]} (degree : P.natDegree ≤ 4) (x : ℝ) :
    primitiveX5 realOps P.coeff x=420*(primitive (X*P)).eval x := by
  rw [primitiveX5,real_sum_range]
  have h := real_shifted_primitive_coeffs (P:=P) (n:=5) (k:=1) (by omega) (by decide) x
  simpa only [firstRow,realOps,pow_one] using h

private theorem real_fixed_coeff (j : ℕ) (hj : j < 6) :
    (dCoeff j:ℝ)=(fixedLobattoFive ℝ).coeff j := by
  rw [fixedLobattoFive,ofFn_coeff_eq_val_of_lt _ hj]
  interval_cases j <;> norm_num [dCoeff,dCoeffs,fixedFiveCoefficients]

theorem jD_actual (x : ℝ) :
    jD realOps x=420*(primitive (fixedLobattoFive ℝ)).eval x := by
  rw [jD,real_sum_range]
  have h := real_shifted_primitive_coeffs (P:=fixedLobattoFive ℝ) (n:=6) (k:=0)
    (Nat.lt_succ_of_le fixed_lobatto_five_natDegree_le) (by decide) x
  rw [pow_zero,one_mul] at h
  rw [←h]
  apply Finset.sum_congr rfl
  intro j hj
  change (dCoeff j:ℝ)*j420 realOps x j=(fixedLobattoFive ℝ).coeff j*j420 realOps x j
  rw [real_fixed_coeff j (Finset.mem_range.mp hj)]

theorem jXD_actual (x : ℝ) :
    jXD realOps x=420*(primitive (X*fixedLobattoFive ℝ)).eval x := by
  rw [jXD,real_sum_range]
  have h := real_shifted_primitive_coeffs (P:=fixedLobattoFive ℝ) (n:=6) (k:=1)
    (Nat.lt_succ_of_le fixed_lobatto_five_natDegree_le) (by decide) x
  rw [pow_one] at h
  rw [←h]
  apply Finset.sum_congr rfl
  intro j hj
  change (dCoeff j:ℝ)*j420 realOps x (j+1)=(fixedLobattoFive ℝ).coeff j*j420 realOps x (j+1)
  rw [real_fixed_coeff j (Finset.mem_range.mp hj)]

#print axioms real_shifted_primitive_coeffs
#print axioms primitiveX5_actual_coeffs
#print axioms jXD_actual

end
end RKResearch.Certified.Graded.ERK12.QZeroSquare
end
