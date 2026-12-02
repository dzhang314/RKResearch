module

public import RKNoUnitCubicNormCarry8
public import Mathlib.Data.Int.Cast.Lemmas

@[expose] public section

/-! # Exclude common vanishing by evaluating the verified Bézout carries -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.NoUnitCubic
open RKResearch.Certified.Arithmetic.IntegerTape
namespace BezoutCarries


private theorem evaluate_zero_prefix {R : Type*} [CommRing R] (x : R) (n : ℕ) (q : Tape) :
    evaluate x (List.replicate n 0 ++ q)=x^n*evaluate x q := by
  induction n with
  | zero => simp [List.replicate]
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,evaluate_cons,Int.cast_zero,zero_add,ih,
      pow_succ',mul_assoc]

private theorem evaluated_step_0 {R : Type*} [CommRing R] (x : R)
    (q2 : evaluate x deflatedNorm2=0) (q3 : evaluate x deflatedNorm3=0) :
    evaluate x carry0=x^8*evaluate x carry1 := by
  have h := congrArg (evaluate x) carry_transition_0
  simp only [evaluate_trim,evaluate_add,evaluate_mul,evaluate_zero_prefix,q2,q3,mul_zero,zero_add,add_zero] at h
  exact h

private theorem evaluated_step_1 {R : Type*} [CommRing R] (x : R)
    (q2 : evaluate x deflatedNorm2=0) (q3 : evaluate x deflatedNorm3=0) :
    evaluate x carry1=x^8*evaluate x carry2 := by
  have h := congrArg (evaluate x) carry_transition_1
  simp only [evaluate_trim,evaluate_add,evaluate_mul,evaluate_zero_prefix,q2,q3,mul_zero,zero_add,add_zero] at h
  exact h

private theorem evaluated_step_2 {R : Type*} [CommRing R] (x : R)
    (q2 : evaluate x deflatedNorm2=0) (q3 : evaluate x deflatedNorm3=0) :
    evaluate x carry2=x^8*evaluate x carry3 := by
  have h := congrArg (evaluate x) carry_transition_2
  simp only [evaluate_trim,evaluate_add,evaluate_mul,evaluate_zero_prefix,q2,q3,mul_zero,zero_add,add_zero] at h
  exact h

private theorem evaluated_step_3 {R : Type*} [CommRing R] (x : R)
    (q2 : evaluate x deflatedNorm2=0) (q3 : evaluate x deflatedNorm3=0) :
    evaluate x carry3=x^8*evaluate x carry4 := by
  have h := congrArg (evaluate x) carry_transition_3
  simp only [evaluate_trim,evaluate_add,evaluate_mul,evaluate_zero_prefix,q2,q3,mul_zero,zero_add,add_zero] at h
  exact h

private theorem evaluated_step_4 {R : Type*} [CommRing R] (x : R)
    (q2 : evaluate x deflatedNorm2=0) (q3 : evaluate x deflatedNorm3=0) :
    evaluate x carry4=x^8*evaluate x carry5 := by
  have h := congrArg (evaluate x) carry_transition_4
  simp only [evaluate_trim,evaluate_add,evaluate_mul,evaluate_zero_prefix,q2,q3,mul_zero,zero_add,add_zero] at h
  exact h

private theorem evaluated_step_5 {R : Type*} [CommRing R] (x : R)
    (q2 : evaluate x deflatedNorm2=0) (q3 : evaluate x deflatedNorm3=0) :
    evaluate x carry5=x^8*evaluate x carry6 := by
  have h := congrArg (evaluate x) carry_transition_5
  simp only [evaluate_trim,evaluate_add,evaluate_mul,evaluate_zero_prefix,q2,q3,mul_zero,zero_add,add_zero] at h
  exact h

private theorem evaluated_step_6 {R : Type*} [CommRing R] (x : R)
    (q2 : evaluate x deflatedNorm2=0) (q3 : evaluate x deflatedNorm3=0) :
    evaluate x carry6=x^8*evaluate x carry7 := by
  have h := congrArg (evaluate x) carry_transition_6
  simp only [evaluate_trim,evaluate_add,evaluate_mul,evaluate_zero_prefix,q2,q3,mul_zero,zero_add,add_zero] at h
  exact h

private theorem evaluated_step_7 {R : Type*} [CommRing R] (x : R)
    (q2 : evaluate x deflatedNorm2=0) (q3 : evaluate x deflatedNorm3=0) :
    evaluate x carry7=x^8*evaluate x carry8 := by
  have h := congrArg (evaluate x) carry_transition_7
  simp only [evaluate_trim,evaluate_add,evaluate_mul,evaluate_zero_prefix,q2,q3,mul_zero,zero_add,add_zero] at h
  exact h

private theorem evaluated_step_8 {R : Type*} [CommRing R] (x : R)
    (q2 : evaluate x deflatedNorm2=0) (q3 : evaluate x deflatedNorm3=0) :
    evaluate x carry8=x^8*evaluate x carry9 := by
  have h := congrArg (evaluate x) carry_transition_8
  simp only [evaluate_trim,evaluate_add,evaluate_mul,evaluate_zero_prefix,q2,q3,mul_zero,zero_add,add_zero] at h
  exact h

theorem no_common_evaluation {K : Type*} [CommRing K] [CharZero K] {x : K}
    (q2 : evaluate x deflatedNorm2=0) (q3 : evaluate x deflatedNorm3=0) : False := by
  have closed9 : evaluate x carry9=0 := rfl
  have closed8 : evaluate x carry8=0 := by rw [evaluated_step_8 x q2 q3,closed9,mul_zero]
  have closed7 : evaluate x carry7=0 := by rw [evaluated_step_7 x q2 q3,closed8,mul_zero]
  have closed6 : evaluate x carry6=0 := by rw [evaluated_step_6 x q2 q3,closed7,mul_zero]
  have closed5 : evaluate x carry5=0 := by rw [evaluated_step_5 x q2 q3,closed6,mul_zero]
  have closed4 : evaluate x carry4=0 := by rw [evaluated_step_4 x q2 q3,closed5,mul_zero]
  have closed3 : evaluate x carry3=0 := by rw [evaluated_step_3 x q2 q3,closed4,mul_zero]
  have closed2 : evaluate x carry2=0 := by rw [evaluated_step_2 x q2 q3,closed3,mul_zero]
  have closed1 : evaluate x carry1=0 := by rw [evaluated_step_1 x q2 q3,closed2,mul_zero]
  have closed0 : evaluate x carry0=0 := by rw [evaluated_step_0 x q2 q3,closed1,mul_zero]

  simp only [carry0,evaluate_constant] at closed0
  exact (Int.cast_ne_zero.mpr (neg_ne_zero.mpr bezout_unit_ne_zero) : ((-bezoutUnit : ℤ) : K) ≠ 0) closed0

#print axioms no_common_evaluation

end BezoutCarries
end RKResearch.Certified.Graded.ERK12.WidthEighteen.NoUnitCubic
