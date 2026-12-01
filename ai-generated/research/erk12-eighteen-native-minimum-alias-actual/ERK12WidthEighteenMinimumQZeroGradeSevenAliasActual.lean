module
public import ERK12QZeroGradeSevenAliasBasis
public import ERK12WidthEighteenMinimumLiveOriginSevenScores
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Polynomial CardinalPair
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- The original strict tableau pays the five alias moments at exact
grade seven; there is no omitted-coordinate or reduced-order hypothesis. -/
theorem actual_minimum_grade_seven_scalar_alias_payment
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    {H : K[X]} (d : H.natDegree ≤ 7) (pure : evalNodes A H∈zeroSpace A 7) :
    H.eval 0=0 ∧ ∀ i : Fin 5,(primitive (X^i.val*H)).eval 1=0 := by
  have zero : evalNodes A H (0:Fin 18)=0 := origin_zeroSpace strict 7 pure
  rw [evalNodes_apply,minimum_strict_origin_clock_zero strict] at zero
  refine ⟨zero,fun i=>?_⟩
  have il := i.isLt
  have m : probe A b i.val (evalNodes A H)=0 :=
    probe_zeroSpace (k:=i.val) ho (by omega) pure
  rw [probe_evalNodes ho H i.val (by omega)] at m
  exact m

theorem actual_minimum_grade_seven_scalar_alias_cross
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    {H : K[X]} (d : H.natDegree ≤ 7) (pure : evalNodes A H∈zeroSpace A 7)
    {a x : K} (ar : originalLobattoClockD a=0) (xr : originalLobattoClockD x=0) :
    H.eval a*(primitive (X*fixedLobattoFive K)).eval x-
      H.eval x*(primitive (X*fixedLobattoFive K)).eval a=0 := by
  obtain ⟨origin,moments⟩ := actual_minimum_grade_seven_scalar_alias_payment strict ho d pure
  exact grade_seven_alias_root_cross d origin moments ar xr

#print axioms actual_minimum_grade_seven_scalar_alias_payment
#print axioms actual_minimum_grade_seven_scalar_alias_cross

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
