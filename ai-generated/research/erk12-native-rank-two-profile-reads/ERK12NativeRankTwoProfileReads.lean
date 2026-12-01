module
public import ERK12NativeAnchoredScalarAdvance
public import ERK12NativeFixedCompletionJacobi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Normalized spectral multiplier on the five literal model clocks. -/
def fixedRankTwoWeight (x : K) : K :=
  x^2*(fixedCompletionD (K:=K)).derivative.eval x

/-- Anchored quintic represented by its five effective coefficients. -/
def fixedRankTwoQuintic (a b c d e : K) : K[X] :=
  monomial 1 a+monomial 2 b+monomial 3 c+monomial 4 d+monomial 5 e

omit [CharZero K] in
theorem fixed_rank_two_quintic_degree (a b c d e : K) :
    (fixedRankTwoQuintic a b c d e).natDegree ≤ 5 := by
  unfold fixedRankTwoQuintic
  repeat' (first | apply natDegree_add_le_of_degree_le |
    (exact (natDegree_monomial_le _).trans (by decide)))

omit [CharZero K] in
theorem fixed_rank_two_quintic_origin (a b c d e : K) :
    (fixedRankTwoQuintic a b c d e).eval 0=0 := by
  simp [fixedRankTwoQuintic,eval_monomial]

omit [CharZero K] in
theorem fixed_rank_two_quintic_eval (a b c d e x : K) :
    (fixedRankTwoQuintic a b c d e).eval x=a*x+b*x^2+c*x^3+d*x^4+e*x^5 := by
  simp [fixedRankTwoQuintic,eval_monomial]

omit [CharZero K] in
theorem fixed_rank_two_quintic_primitive_eval (a b c d e x : K) :
    (primitive (fixedRankTwoQuintic a b c d e)).eval x=
      (a/2)*x^2+(b/3)*x^3+(c/4)*x^4+(d/5)*x^5+(e/6)*x^6 := by
  simp only [fixedRankTwoQuintic,map_add,primitive_monomial,eval_add,eval_monomial,
    Nat.reduceAdd,Nat.cast_ofNat]

theorem fixed_rank_two_weight_eval (x : K) :
    fixedRankTwoWeight x=x^2*(5*x^4-10*x^3+(75/11)*x^2-(20/11)*x+5/33) := by
  simp only [fixedRankTwoWeight,fixedCompletionD,fixedCompletionLower,derivative_add,
    derivative_sub,derivative_neg,derivative_mul,derivative_C,derivative_X_pow,
    derivative_X,zero_mul,zero_add,eval_add,eval_sub,eval_neg,eval_mul,eval_pow,
    eval_X,eval_C,eval_one,eval_zero,Nat.cast_ofNat,Nat.reduceSub]
  ring

def fixedRankTwoInput0 (K : Type*) [Field K] : K[X] :=
  fixedRankTwoQuintic (-5/264) (35/132) (-35/33) (35/22) (-35/44)

def fixedRankTwoInput1 (K : Type*) [Field K] : K[X] :=
  fixedRankTwoQuintic (5/132) (-20/33) (30/11) (-50/11) (5/2)

def fixedRankTwoInput2 (K : Type*) [Field K] : K[X] :=
  fixedRankTwoQuintic (-5/33) (30/11) (-150/11) 25 (-15)

/-- Exact forward ratios for all three nonzero-top endpoint profiles.
The third profile is stated with its literal endpoint denominator
cleared and works on every root in characteristic zero. -/
theorem fixed_rank_two_profile_reads {x : K} (root : originalLobattoClockD x=0) :
    (fixedRankTwoInput0 K).eval x=(x-1)*fixedRankTwoWeight x ∧
    (primitive (fixedRankTwoInput0 K)).eval x=((x-1)*fixedRankTwoWeight x)*((7-12*x)/60) ∧
    (fixedRankTwoInput1 K).eval x=fixedRankTwoWeight x ∧
    (primitive (fixedRankTwoInput1 K)).eval x=fixedRankTwoWeight x*((1-x)/6) ∧
    (x-1)*(fixedRankTwoInput2 K).eval x=fixedRankTwoWeight x ∧
    (x-1)*(primitive (fixedRankTwoInput2 K)).eval x=fixedRankTwoWeight x*((1-x)/2) := by
  unfold originalLobattoClockD at root
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp only [fixedRankTwoInput0,fixed_rank_two_quintic_eval,fixed_rank_two_weight_eval]
    linear_combination (-5*x*(2*x-1)/264)*root
  · simp only [fixedRankTwoInput0,fixed_rank_two_quintic_primitive_eval,fixed_rank_two_weight_eval]
    linear_combination (x^2*(12*x-13)/1584)*root
  · simp only [fixedRankTwoInput1,fixed_rank_two_quintic_eval,fixed_rank_two_weight_eval]
    linear_combination (-5*x/132)*root
  · simp only [fixedRankTwoInput1,fixed_rank_two_quintic_primitive_eval,fixed_rank_two_weight_eval]
    linear_combination (5*x^2/792)*root
  · simp only [fixedRankTwoInput2,fixed_rank_two_quintic_eval,fixed_rank_two_weight_eval]
    linear_combination (-5*x/33)*root
  · simp only [fixedRankTwoInput2,fixed_rank_two_quintic_primitive_eval,fixed_rank_two_weight_eval]
    ring

#print axioms fixed_rank_two_profile_reads
end
end RKResearch.Certified.Graded.ERK12
end
