module
public import ERK12WidthEighteenAllRawSignedPools
public import ERK12WidthEighteenDelayedModelSpill
public import ERK12NativeCardinalPairBezout
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock
open RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair ERK12.ProtectedPools
open scoped Matrix BigOperators Classical
noncomputable section

section Generic
variable {K : Type*} [Field K]

/-- A constant numerical read on a literal clock fibre factors
out of its signed ordinary weight pool. -/
theorem pool_factor_of_local_constant {s : ℕ} (b c v : Fin s → K) (a t : K)
    (agree : ∀ i,c i=a → v i=t) :
    clockCharge b c v a=t*clockCharge (1:Fin s→K) c b a := by
  simp only [clockCharge,clockPart,row_apply,dotProduct,Finset.mul_sum,Pi.one_apply,one_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : c i=a
  · simp [h,agree i h,mul_comm]
  · simp [h]

theorem ghost_clock_pool_is_zero {s : ℕ} {b : Fin s→K}
    (c v : Fin s→K) (a : K) (raw : v∈ghostSpace b) :
    clockCharge b c v a=0 := by
  simp only [clockCharge,clockPart,row_apply,dotProduct]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : c i=a
  · simp only [h,ite_true,mem_ghostSpace.mp raw i]
  · simp [h]

end Generic
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

private theorem actual_normalized_terminal_exact_pool
    (live : b (Fin.last 17)≠0) (unit : nodes A (Fin.last 17)=1) (a : K) :
    clockCharge b (reflectedClock A) (sharpNormalizedTerminal b) a=
      if a=0 then (1:K)/42 else 0 := by
  let Y := reflectedClock A
  let t := Fin.last 17
  have yt : Y t=0 := by
    change (1:K)-nodes A (Fin.last 17)=0
    rw [unit,sub_self]
  have mask : clockPart Y a (coordinate (K:=K) t)=
      if Y t=a then coordinate (K:=K) t else 0 := by
    ext i
    by_cases h : i=t
    · subst i; by_cases atA : Y t=a <;> simp [clockPart,atA]
    · by_cases atA : Y t=a <;> simp [clockPart,atA,coordinate,h]
  change clockCharge b Y (((42:K)*b t)⁻¹ • coordinate t) a=_
  rw [←clockPoolForm_apply,map_smul,smul_eq_mul,clockPoolForm_apply]
  change ((42:K)*b t)⁻¹*row b (clockPart Y a (coordinate t))=_
  rw [mask,yt]
  by_cases za : a=0
  · subst a
    simp only [ite_true,row_coordinate]
    have guard : b t≠0 := live
    field_simp [guard]
  · rw [ite_eq_right za,ite_eq_right (Ne.symm za),map_zero,mul_zero]

/-- Pooled terminal model, independently of the head polynomial's
degree or whether it vanishes. Physical weights may be signed;
only the true separate ordinary pools of eta are zero. -/
theorem actual_all_raw_pooled_terminal_model
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {g w η : Fin 18 → K} {Q : K[X]} {α : K}
    (core : g∈sharpRawAnchoredBalanced A b) (raw : w∈ghostSpace b)
    (balanced : ∀ a,clockCharge b (reflectedClock A) η a=0)
    (model : unitSixModel A=sharpNormalizedTerminal b+g+weightedEval (nodes A) w Q+α • η)
    (a : K) :
    ((1-a)*originalLobattoClockD (1-a))*clockCharge 1 (reflectedClock A) b a=
      if a=0 then (1:K)/42 else 0 := by
  let Y := reflectedClock A
  have headRaw : weightedEval (nodes A) w Q∈ghostSpace b := by
    apply mem_ghostSpace.mpr
    intro i
    rw [weightedEval_apply,mul_left_comm,mem_ghostSpace.mp raw i,mul_zero]
  have gRaw : g∈ghostSpace b := (mem_sharpRawAnchoredBalanced.mp core).1.1
  have constant (i : Fin 18) (atA : Y i=a) :
      unitSixModel A i=(1-a)*originalLobattoClockD (1-a) := by
    change (1:K)-nodes A i=a at atA
    have label : nodes A i=1-a := by linear_combination -atA
    rw [unitSixModel_at,label]
    rfl
  rw [←pool_factor_of_local_constant b Y (unitSixModel A) a _ constant]
  have e := congrArg (clockPoolForm b Y a) model
  simp only [map_add,map_smul,smul_eq_mul,clockPoolForm_apply] at e
  rw [e,ghost_clock_pool_is_zero Y g a gRaw,
    ghost_clock_pool_is_zero Y _ a headRaw,balanced a,mul_zero,add_zero,add_zero,add_zero]
  have prot := actual_sharp_protected_successors_native strict ho f6
  have t := actual_normalized_terminal_exact_pool prot.lastLive prot.lastUnit a
  rw [←clockPoolForm_apply,sharpNormalizedTerminal,map_smul,smul_eq_mul,clockPoolForm_apply] at t
  exact t

#print axioms actual_all_raw_pooled_terminal_model

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
