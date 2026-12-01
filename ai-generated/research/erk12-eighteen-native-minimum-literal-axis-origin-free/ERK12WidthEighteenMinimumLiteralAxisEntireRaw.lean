module
public import ERK12WidthEighteenMinimumLiteralAxisOriginFree
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

private theorem unit_six_model_at_unit {i : Fin 18} (unit : nodes A i=1) :
    unitSixModel A i=1 := by
  rw [unitSixModel_at]
  dsimp only
  rw [unit]
  norm_num

/-- A paid literal last-live axis and entirely raw original sextic
fix the individual terminal weight, and bind the scalar model
pointwise on every living physical row. -/
theorem actual_minimum_literal_axis_entire_raw_model
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) :
    nodes A t=1 ∧ b t=1/42 ∧
      ∀ i, b i≠0 → unitSixModel A i=coordinate (K:=K) t i := by
  have unit := actual_last_active_E6_axis_is_unit strict ho last axis
  have m := actual_last_active_E6_axis_model strict ho last axis
  have flat : WidthPureRank A 6≤WidthPureRank A 5+1 := by
    rw [f6,actual_width18_quintic_pure_rank_five strict ho]
  have atEnd := live_grade_six_axis_kills_six_of_flat strict ho flat last.live axis m
  have c : coordinate (K:=K) t t=1 := by simp [coordinate]
  change coordinate (K:=K) t t-(42*b t)*unitSixModel A t=0 at atEnd
  rw [c,unit_six_model_at_unit unit,mul_one] at atEnd
  have weight : (42:K)*b t=1 := (sub_eq_zero.mp atEnd).symm
  have normal : coordinate (K:=K) t-unitSixModel A∈ghostSpace b := by
    rw [weight,one_smul] at m
    exact raw m
  refine ⟨unit,?_,?_⟩
  · exact (eq_div_iff (by norm_num : (42:K)≠0)).mpr (by rw [mul_comm]; exact weight)
  · intro i live
    have z := (mul_eq_zero.mp (mem_ghostSpace.mp normal i)).resolve_left live
    exact (sub_eq_zero.mp z).symm

/-- Each original living row other than the last live slot is off
unit and lies on the original zero or the fixed Lobatto quintic.
The assertion is a support theorem and permits repeated living
rows at a scored abscissa. -/
theorem actual_minimum_literal_axis_entire_raw_clock_support
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) :
    nodes A t=1 ∧ b t=1/42 ∧ ∀ i, i≠t → b i≠0 → nodes A i≠1 ∧
      (nodes A i=0 ∨
        132*(nodes A i)^5-330*(nodes A i)^4+300*(nodes A i)^3-
        120*(nodes A i)^2+20*nodes A i-1=0) := by
  obtain ⟨unit,weight,model⟩ := actual_minimum_literal_axis_entire_raw_model strict ho f6 last axis raw
  refine ⟨unit,weight,?_⟩
  intro i other live
  have atZero := model i live
  have c : coordinate (K:=K) t i=0 := by simp [coordinate,other]
  rw [c] at atZero
  refine ⟨?_,?_⟩
  · intro iu
    exact one_ne_zero ((unit_six_model_at_unit iu).symm.trans atZero)
  · rw [unitSixModel_at] at atZero
    exact mul_eq_zero.mp atZero

#print axioms actual_minimum_literal_axis_entire_raw_model
#print axioms actual_minimum_literal_axis_entire_raw_clock_support

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
