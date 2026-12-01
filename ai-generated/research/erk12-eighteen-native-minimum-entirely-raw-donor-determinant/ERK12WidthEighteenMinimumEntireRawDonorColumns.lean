module
public import ERK12RawDonorPrimitiveDeterminant
public import ERK12WidthEighteenMinimumEntireRawLivePrimitives
public import ERK12WidthEighteenMinimumInternalRawKernel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]

def earlyRawDonorScale (K : Type*) [Field K] (k : Fin 3) : K :=
  if k=0 then 12 else 60

def earlyRawDonorPayload (A : Matrix (Fin 18) (Fin 18) K) (x y : K)
    (k : Fin 3) : Fin 18→K :=
  earlyRawDonorScale K k •
    ((fun j=>(nodes A j)^(k.val+3))-(x+y) • (fun j=>(nodes A j)^(k.val+2))+
      (x*y) • (fun j=>(nodes A j)^(k.val+1)))

variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

theorem early_raw_donor_payload_factor (x y : K) (k : Fin 3) (j : Fin 18) :
    earlyRawDonorPayload A x y k j=
      earlyRawDonorScale K k*(nodes A j)^(k.val+1)*((nodes A j-x)*(nodes A j-y)) := by
  simp only [earlyRawDonorPayload,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [show k.val+3=(k.val+1)+2 by omega,show k.val+2=(k.val+1)+1 by omega]
  simp only [pow_add,pow_one]
  ring

theorem early_raw_donor_payload_zero (x y : K) (k : Fin 3) {j : Fin 18}
    (oneOf : nodes A j=0 ∨ nodes A j=x ∨ nodes A j=y) :
    earlyRawDonorPayload A x y k j=0 := by
  rw [early_raw_donor_payload_factor]
  rcases oneOf with o|a|d
  · rw [o,zero_pow (Nat.succ_ne_zero k.val),mul_zero,zero_mul]
  · rw [a,sub_self,zero_mul,mul_zero]
  · rw [d,sub_self,mul_zero,mul_zero]

variable [CharZero K]

private theorem entirely_raw_living_monomial_fraction
    (raw : zeroSpace A 6≤ghostSpace b) {j : Fin 18} (live : b j≠0)
    (d : ℕ) (degree : d≤5) :
    mat A (fun i=>(nodes A i)^d) j=(nodes A j)^(d+1)/((d+1:ℕ):K) := by
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))).mpr
  rw [mul_comm]
  exact entirely_raw_living_monomial_exact raw live degree

theorem early_raw_donor_full_column_paid
    (raw : zeroSpace A 6≤ghostSpace b) {j : Fin 18} (live : b j≠0)
    (x y : K) (k : Fin 3) :
    mat A (earlyRawDonorPayload A x y k) j=earlyRawDonorRead x y (nodes A j) k := by
  simp only [earlyRawDonorPayload,map_smul,map_sub,map_add,Pi.smul_apply,Pi.add_apply,
    Pi.sub_apply,smul_eq_mul]
  rw [entirely_raw_living_monomial_fraction raw live (k.val+3) (by omega),
    entirely_raw_living_monomial_fraction raw live (k.val+2) (by omega),
    entirely_raw_living_monomial_fraction raw live (k.val+1) (by omega)]
  fin_cases k <;> norm_num [earlyRawDonorScale,earlyRawDonorRead] <;> ring

/-- The actual internal raw mask leaves the paid physical read
unchanged at a living row, provided every earlier living clock
is a root of the same polynomial payload. No raw tap is omitted. -/
theorem early_raw_donor_masked_column_paid
    (strict : ∀ i j,i≤j → A i j=0) (raw : zeroSpace A 6≤ghostSpace b)
    {j : Fin 18} (live : b j≠0) (x y : K)
    (pre : ∀ i < j,b i≠0 → nodes A i=0 ∨ nodes A i=x ∨ nodes A i=y)
    (k : Fin 3) :
    mat A (diag (ghostIndicator (minimumInternalMaskWeights b))
      (earlyRawDonorPayload A x y k)) j=earlyRawDonorRead x y (nodes A j) k := by
  classical
  let P := earlyRawDonorPayload A x y k
  let a := minimumInternalMaskWeights b
  let W := diag (ghostIndicator a) P
  have visible (i : Fin 18) (before : i < j) : W i=P i := by
    change (diag (ghostIndicator a) P) i=P i
    rw [ghostIndicator_row]
    by_cases keep : a i=0
    · simp [ghostRestrictRow,keep]
    · have p0 : P i=0 := by
        apply early_raw_donor_payload_zero
        by_cases origin : i=0
        · subst i
          exact Or.inl (by
            simp [nodes,Matrix.mulVec,dotProduct,fun q=>strict 0 q (Fin.zero_le q)])
        · have living : b i≠0 := by
            simpa [a,minimumInternalMaskWeights,origin] using keep
          exact pre i before living
      simp [ghostRestrictRow,keep,p0]
  have cut := causal_mat strict j (W-P) (fun i before=>by
    change W i-P i=0
    rw [visible i before,sub_self])
  have same : mat A W j=mat A P j := by
    rw [map_sub] at cut
    exact sub_eq_zero.mp cut
  exact same.trans (early_raw_donor_full_column_paid raw live x y k)

#print axioms early_raw_donor_full_column_paid
#print axioms early_raw_donor_masked_column_paid

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
