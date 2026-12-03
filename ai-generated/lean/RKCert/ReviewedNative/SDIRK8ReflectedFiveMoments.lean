module

public import RKCert.ReviewedNative.SDIRK8FivePrefixMoments
import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace RKResearch.Certified.Graded.RearRead
open GradedPathHeight.Words ShiftedWords
open scoped Matrix BigOperators
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] [CharZero K]
variable {A : Matrix I I K} {b : I→K}

omit [DecidableEq I] [CharZero K] in
theorem read_last_marks (A : Matrix I I K) (b : I→K) (z : K) (k : ℕ) (x : I→K) :
    reading A b (List.replicate k (.mark z)) x=∑ i,b i*((nodes A i-z)^k*x i) := by
  induction k generalizing x with
  | zero => simp only [List.replicate_zero,reading,row_apply,dotProduct,pow_zero,one_mul]
  | succ k ih =>
    rw [List.replicate_succ]
    change reading A b (List.replicate k (.mark z)) (act A (.mark z) x)=_
    rw [ih,act_mark]
    apply Finset.sum_congr rfl
    intro i _
    change b i*((nodes A i-z)^k*((nodes A i-z)*x i))=_
    rw [pow_succ,mul_assoc]

theorem model_suffix_moments (g : K) {k : ℕ} (hk : k≤4) :
    (40320:K)*((-1)^k*model (List.replicate 3 (.hop g)++List.replicate k (.mark 1)) 1)=FivePrefix.M g k := by
  interval_cases k <;> norm_num [FivePrefix.M,FivePrefix.momentCoeffs,IntegerPolyRootReplay.eval,
    List.replicate_succ,model] <;> ring

/-- These are true readings on the original tableau, with N³1 on the
right and powers of 1−c on the left; the seed is not normalized. -/
theorem actual_suffix_moments (o : HasOrder 8 A b) (g : K) {k : ℕ} (hk : k≤4) :
    (40320:K)*((fun i=>b i*(1-nodes A i)^k) ⬝ᵥ fw (edgeMatrix A g) 3 1)=FivePrefix.M g k := by
  have tr:=reading_one o (List.replicate 3 (.hop g)++List.replicate k (.mark 1))
    (by simp only [List.length_append,List.length_replicate];omega)
  rw [read_hops,read_last_marks] at tr
  rw [←model_suffix_moments g hk,←tr]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : (1-nodes A i)^k=(-1:K)^k*(nodes A i-1)^k:=by rw [←mul_pow];congr 1;ring
  change (b i*(1-nodes A i)^k)*_=_
  rw [e]
  ring

end RKResearch.Certified.Graded.RearRead
