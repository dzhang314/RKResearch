module
public import ERK12WidthEighteenSharpPoolLocalAnnihilator
public import ERK12WidthEighteenSharpNumericalComplement
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.Endpoint.WeightedClock ERK11BudgetFive
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Separate actual b and h pools force all nonzero weighted
physical coordinates to share one numerical label. The statement
allows the input column to be outside either pure bank. -/
theorem actual_sharp_joint_pools_one_weighted_clock
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {v : Fin 18 → K} (bZero : ∀ x,clockCharge b (reflectedClock A) v x=0)
    (hZero : ∀ x,clockCharge (quadraticSeed A b) (reflectedClock A) v x=0)
    {i j : Fin 18} (li : b i*v i ≠ 0) (lj : b j*v j ≠ 0) :
    reflectedClock A i=reflectedClock A j := by
  let E := sharpNumericalBase A
  let y := reflectedClock A
  let a := y i
  let d := y j
  change a=d
  by_contra different
  obtain ⟨η,_,extension⟩ := actual_sharp_numerical_complement strict ho f6
  let ξ := clockPart y a (diag b v)
  let ζ := clockPart y d (diag b v)
  have ξE : ξ ∈ annih E := actual_sharp_pool_weighted_local_annihilator strict ho f6 bZero hZero a
  have ζE : ζ ∈ annih E := actual_sharp_pool_weighted_local_annihilator strict ho f6 bZero hZero d
  have ξOn : ξ i=b i*v i := by change (clockPart y a (diag b v)) i=_; simp [clockPart,a,diag_apply]
  have ζOn : ζ j=b j*v j := by change (clockPart y d (diag b v)) j=_; simp [clockPart,d,diag_apply]
  have ξOff (k : Fin 18) (kO : y k ≠ a) : ξ k=0 := by simp [ξ,clockPart,kO]
  have ζOff (k : Fin 18) (kO : y k ≠ d) : ζ k=0 := by simp [ζ,clockPart,kO]
  let α := row ξ η
  let γ := row ζ η
  have α0 : α ≠ 0 := by
    intro zero
    have ξT := extension ξ ξE zero
    have no := actual_sharp_no_one_clock_annihilator strict ho f6 ξT ξOff
    exact li (ξOn.symm.trans (congrFun no i))
  let q := γ • ξ-α • ζ
  have qE : q ∈ annih E := (annih E).sub_mem ((annih E).smul_mem _ ξE) ((annih E).smul_mem _ ζE)
  have qη : row q η=0 := by
    rw [row_apply,dotProduct_comm,←row_apply]
    simp only [q,map_sub,map_smul,smul_eq_mul]
    have tξ : row η ξ=α := by rw [row_apply,dotProduct_comm,←row_apply]
    have tζ : row η ζ=γ := by rw [row_apply,dotProduct_comm,←row_apply]
    rw [tξ,tζ]
    ring
  have qT := extension q qE qη
  have qOff (k : Fin 18) (a0 : y k ≠ a) (d0 : y k ≠ d) : q k=0 := by
    simp only [q,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ξOff k a0,ζOff k d0,mul_zero,sub_zero]
  have qj : q j=-(α*(b j*v j)) := by
    simp only [q,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ξOff j (Ne.symm different),ζOn,mul_zero,zero_sub]
  have no := (actual_sharp_two_local_mask_exits strict ho f6).2 q qT a d qOff
  exact neg_ne_zero.mpr (mul_ne_zero α0 lj) (qj.symm.trans (congrFun no j))

/-- If the actual column also belongs to the physical grade-five
clock spread, its paid degree-four weighted band has no residual
nonzero single-clock after both original pools vanish. -/
theorem actual_sharp_spread_joint_pools_raw
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {v : Fin 18 → K} (whereV : v ∈ sharpForwardClockSpread A)
    (bZero : ∀ x,clockCharge b (reflectedClock A) v x=0)
    (hZero : ∀ x,clockCharge (quadraticSeed A b) (reflectedClock A) v x=0) :
    v ∈ ghostSpace b := by
  by_contra live
  obtain ⟨i,act⟩ : ∃ i,b i*v i ≠ 0 := by
    by_contra no
    apply live
    exact mem_ghostSpace.mpr (fun i=>not_not.mp (fun bad=>no ⟨i,bad⟩))
  apply live
  apply (actual_sharp_two_local_mask_exits strict ho f6).1 v whereV (reflectedClock A i)
  intro j off
  rw [diag_apply]
  by_contra actJ
  exact off (actual_sharp_joint_pools_one_weighted_clock strict ho f6 bZero hZero actJ act)

#print axioms actual_sharp_joint_pools_one_weighted_clock
#print axioms actual_sharp_spread_joint_pools_raw
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
