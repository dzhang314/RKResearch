module
public import ERK12WidthEighteenNoSpillFibres
public import RKCert.ReviewedNative.ForwardNodalGain
public import RKCert.ReviewedNative.NativeClockStaircase
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse RKCert.Endpoint Module
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Exact unit grade-five to grade-six growth forces no living
spill, without assuming any ghost count, sign, or abstract
projection away from living coordinates. -/
theorem actual_width18_noSpill_of_unit_pure_growth
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b)
    (rank : WidthPureRank A 6≤WidthPureRank A 5+1) :
    NoLivingSpill A b := by
  have separation : PolySeparated A 5 :=
    PolySeparated.of_coeff (explicit_coeff_separated strict ho (q:=5) (by decide))
  have escape : ¬ (zeroSpace A 5).map (diag (nodes A))≤zeroSpace A 5 := by
    intro stable
    have big := clock_invariant_outgoing strict separation le_rfl stable
    change WidthPureRank A 5+3≤WidthPureRank A 6 at big
    omega
  have spread := zeroSpace_clock_step_of_unit (A:=A) (n:=5) rank escape
  intro v pure
  change v∈zeroSpace A (5+1) at pure
  rw [spread] at pure
  obtain ⟨u,hu,_,⟨w,hw,rfl⟩,rfl⟩ := Submodule.mem_sup.mp pure
  refine ⟨u+w,(zeroSpace A 5).add_mem hu hw,-w,(zeroSpace A 5).neg_mem hw,?_⟩
  ext i
  simp only [diag_apply,Pi.add_apply,Pi.neg_apply,reflectedClock,Pi.sub_apply,Pi.one_apply]
  ring

theorem actual_width18_five_six_seven_enters_noSpill
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b)
    (f5 : WidthPureRank A 5=6) (f6 : WidthPureRank A 6=7) :
    NoLivingSpill A b :=
  actual_width18_noSpill_of_unit_pure_growth strict ho (by rw [f5,f6])

#print axioms actual_width18_noSpill_of_unit_pure_growth
#print axioms actual_width18_five_six_seven_enters_noSpill

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
