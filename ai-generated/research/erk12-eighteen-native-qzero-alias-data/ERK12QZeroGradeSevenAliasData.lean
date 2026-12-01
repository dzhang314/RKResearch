module
public import ERK12WeightXOneMinusXFixedFive
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.CardinalPair

open Polynomial
open scoped BigOperators Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- Literal coefficients of the two degree-seven Lobatto aliases. -/
def gradeSevenAliasFirstCoeffs (K : Type*) [Field K] : Fin 8 → K :=
  ![0,1,-21,140,-420,630,-462,132]

def gradeSevenAliasSecondCoeffs (K : Type*) [Field K] : Fin 8 → K :=
  ![0,0,-1/2,20/3,-30,60,-55,132/7]

def gradeSevenAliasFirst (K : Type*) [Field K] : K[X] :=
  ofFn 8 (gradeSevenAliasFirstCoeffs K)

def gradeSevenAliasSecond (K : Type*) [Field K] : K[X] :=
  ofFn 8 (gradeSevenAliasSecondCoeffs K)

omit [CharZero K] in
private theorem coefficient (n i : ℕ) (a : Fin n → K) :
    (ofFn n a).coeff i = if h : i < n then a ⟨i,h⟩ else 0 := by
  split
  · exact ofFn_coeff_eq_val_of_lt _ ‹_›
  · exact ofFn_coeff_eq_zero_of_ge _ (by omega)

omit [CharZero K] in
private theorem grade_seven_alias_degree {a : Fin 8 → K} :
    (ofFn 8 a).natDegree ≤ 7 :=
  Nat.le_of_lt_succ (ofFn_natDegree_lt (by decide) _)

theorem grade_seven_alias_degrees :
    (gradeSevenAliasFirst K).natDegree ≤ 7 ∧ (gradeSevenAliasSecond K).natDegree ≤ 7 :=
  ⟨grade_seven_alias_degree,grade_seven_alias_degree⟩

theorem grade_seven_alias_top_coefficients :
    (gradeSevenAliasFirst K).coeff 7=132 ∧ (gradeSevenAliasSecond K).coeff 7=132/7 ∧
    (gradeSevenAliasFirst K).coeff 6= -462 ∧ (gradeSevenAliasSecond K).coeff 6= -55 := by
  norm_num [gradeSevenAliasFirst,gradeSevenAliasSecond,coefficient,
    gradeSevenAliasFirstCoeffs,gradeSevenAliasSecondCoeffs]

theorem grade_seven_alias_anchors :
    (gradeSevenAliasFirst K).eval 0=0 ∧ (gradeSevenAliasSecond K).eval 0=0 := by
  simp only [←coeff_zero_eq_eval_zero]
  norm_num [gradeSevenAliasFirst,gradeSevenAliasSecond,coefficient,
    gradeSevenAliasFirstCoeffs,gradeSevenAliasSecondCoeffs]

omit [CharZero K] in
private theorem primitive_moment_of_eight (a : Fin 8 → K) (k : ℕ) :
    (primitive (X^k*ofFn 8 a)).eval 1=∑ j : Fin 8,a j/((k+j.val+1:ℕ):K) := by
  rw [ofFn_eq_sum_monomial,Finset.mul_sum,map_sum,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [X_pow_mul_monomial,primitive_monomial,eval_monomial,one_pow,mul_one]
  congr 2
  omega

theorem grade_seven_alias_first_moment (i : Fin 5) :
    (primitive (X^i.val*gradeSevenAliasFirst K)).eval 1=0 := by
  rw [gradeSevenAliasFirst,primitive_moment_of_eight]
  fin_cases i <;> norm_num [gradeSevenAliasFirstCoeffs,Fin.sum_univ_succ]

theorem grade_seven_alias_second_moment (i : Fin 5) :
    (primitive (X^i.val*gradeSevenAliasSecond K)).eval 1=0 := by
  rw [gradeSevenAliasSecond,primitive_moment_of_eight]
  fin_cases i <;> norm_num [gradeSevenAliasSecondCoeffs,Fin.sum_univ_succ]

theorem grade_seven_alias_first_eq :
    gradeSevenAliasFirst K=(X-1)*(X*fixedLobattoFive K) := by
  have x : (X:K[X]).natDegree ≤ 1 := by simp
  have y : (X*fixedLobattoFive K).natDegree ≤ 6 :=
    natDegree_mul_le_of_le x fixed_lobatto_five_natDegree_le
  have z : (X*(X*fixedLobattoFive K)-X*fixedLobattoFive K).natDegree ≤ 7 :=
    natDegree_sub_le_of_le (natDegree_mul_le_of_le x y) (y.trans (by decide : 6 ≤ 7))
  rw [sub_mul,one_mul]
  ext i
  by_cases h : i < 8
  · interval_cases i <;>
      norm_num [gradeSevenAliasFirst,gradeSevenAliasFirstCoeffs,coefficient,
        coeff_sub,coeff_X_mul_zero,coeff_X_mul,fixedLobattoFive,fixedFiveCoefficients]
  · rw [coeff_eq_zero_of_natDegree_lt ((grade_seven_alias_degrees (K:=K)).1.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (z.trans_lt (by omega))]

theorem grade_seven_alias_second_eq :
    gradeSevenAliasSecond K=primitive (X*fixedLobattoFive K) := by
  have x : (X:K[X]).natDegree ≤ 1 := by simp
  have y : (X*fixedLobattoFive K).natDegree ≤ 6 :=
    natDegree_mul_le_of_le x fixed_lobatto_five_natDegree_le
  have z : (primitive (X*fixedLobattoFive K)).natDegree ≤ 7 :=
    primitive_natDegree_le y
  ext i
  by_cases h : i < 8
  · interval_cases i <;>
      norm_num [gradeSevenAliasSecond,gradeSevenAliasSecondCoeffs,coefficient,
        primitive_coeff_zero,primitive_coeff_succ,coeff_X_mul_zero,coeff_X_mul,
        fixedLobattoFive,fixedFiveCoefficients]
  · rw [coeff_eq_zero_of_natDegree_lt ((grade_seven_alias_degrees (K:=K)).2.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (z.trans_lt (by omega))]

#print axioms grade_seven_alias_first_moment
#print axioms grade_seven_alias_second_moment
#print axioms grade_seven_alias_first_eq
#print axioms grade_seven_alias_second_eq

end
end RKResearch.Certified.Graded.ERK12.CardinalPair
end
