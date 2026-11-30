module
public import SDIRKSevenAACornerBankData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open scoped BigOperators Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem aaCornerSeed_one : aaBankSeed (1:K)=![1,2,3] := by
  funext i
  fin_cases i <;> norm_num [aaBankSeed,arithmeticH,localClock]

theorem aaCornerSeed_two : aaBankSeed (2:K)=![1,1,1] := by
  funext i
  fin_cases i <;> norm_num [aaBankSeed,arithmeticH,localClock]

theorem aaCornerSeed_one_ne (i : Fin 3) : aaBankSeed (1:K) i≠0 := by
  rw [aaCornerSeed_one]
  fin_cases i <;> norm_num

theorem aaCornerSeed_two_ne (i : Fin 3) : aaBankSeed (2:K) i≠0 := by
  rw [aaCornerSeed_two]
  fin_cases i <;> norm_num

private theorem bankClock_F1 (z : K) : aaBankClock false z 1=![1,2,3] := by
  funext i; fin_cases i <;> norm_num [aaBankClock,localClock]
private theorem bankClock_F2 (z : K) : aaBankClock false z 2=![1,3,5] := by
  funext i; fin_cases i <;> norm_num [aaBankClock,localClock]
private theorem bankClock_R1 (z : K) : aaBankClock true z 1=![z-1,z-2,z-3] := by
  funext i; fin_cases i <;> norm_num [aaBankClock,localClock]
private theorem bankClock_R2 (z : K) : aaBankClock true z 2=![z-1,z-3,z-5] := by
  funext i; fin_cases i <;> norm_num [aaBankClock,localClock]

private theorem den_F1 : aaCardinalDen (![1,2,3] : Fin 3→K)=![2,-1,2] := by
  funext i; fin_cases i <;> norm_num [aaCardinalDen,aaOthers]
private theorem den_F2 : aaCardinalDen (![1,3,5] : Fin 3→K)=![8,-4,8] := by
  funext i; fin_cases i <;> norm_num [aaCardinalDen,aaOthers]
private theorem den_R1 (z : K) : aaCardinalDen ![z-1,z-2,z-3]=![2,-1,2] := by
  funext i; fin_cases i <;> norm_num [aaCardinalDen,aaOthers] <;> ring
private theorem den_R2 (z : K) : aaCardinalDen ![z-1,z-3,z-5]=![8,-4,8] := by
  funext i; fin_cases i <;> norm_num [aaCardinalDen,aaOthers] <;> ring

set_option maxHeartbeats 6000000 in
theorem aaCornerBank_F1 (z : K) : aaBankColumns false z 1=cornerF1 z := by
  unfold aaBankColumns
  rw [bankClock_F1,aaCornerSeed_one]
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [aaInterpolate,aaLagrange,den_F1,aaCardinalNum,aaOthers,cornerF1,legScalar,
      Fin.sum_univ_three,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] <;> ring

set_option maxHeartbeats 6000000 in
theorem aaCornerBank_F2 (z : K) : aaBankColumns false z 2=cornerF2 z := by
  unfold aaBankColumns
  rw [bankClock_F2,aaCornerSeed_two]
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [aaInterpolate,aaLagrange,den_F2,aaCardinalNum,aaOthers,cornerF2,legScalar,
      Fin.sum_univ_three,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] <;> ring

set_option maxHeartbeats 6000000 in
theorem aaCornerBank_R1 (z : K) : aaBankColumns true z 1=cornerR1 z := by
  unfold aaBankColumns
  rw [bankClock_R1,aaCornerSeed_one]
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [aaInterpolate,aaLagrange,den_R1,aaCardinalNum,aaOthers,cornerR1,legScalar,
      Fin.sum_univ_three,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] <;> ring

set_option maxHeartbeats 6000000 in
theorem aaCornerBank_R2 (z : K) : aaBankColumns true z 2=cornerR2 z := by
  unfold aaBankColumns
  rw [bankClock_R2,aaCornerSeed_two]
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [aaInterpolate,aaLagrange,den_R2,aaCardinalNum,aaOthers,cornerR2,legScalar,
      Fin.sum_univ_three,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] <;> ring

#print axioms aaCornerBank_F1
#print axioms aaCornerBank_R2

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
