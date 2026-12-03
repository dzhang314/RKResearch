module

public import RKCert.ReviewedNative.SDIRK8NinthPhysicalLayouts1
public import RKCert.ReviewedNative.SDIRK8NinthPhysicalLayouts2
public import RKCert.ReviewedNative.SDIRK8NinthPhysicalLayouts3
public import RKCert.ReviewedNative.SDIRK8NinthPhysicalLayouts4
public import RKCert.ReviewedNative.SDIRK8NinthPhysicalLayouts5
public import RKCert.ReviewedNative.SDIRK8NinthPhysicalLayouts6

import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open SmallProjectiveCubicCut IntegerPolyRootReplay PackedCuts ShiftedWords GradedPathHeight

variable {K : Type*} [Field K] [CharZero K]

theorem all_layouts_rejected (m e : Fin 6) (diff : m≠e) : Rejected K (m.val+1) (e.val+1) := by
  fin_cases m <;> fin_cases e
  · exact False.elim (diff rfl)
  · exact layout12
  · exact layout13
  · exact layout14
  · exact layout15
  · exact layout16
  · exact layout21
  · exact False.elim (diff rfl)
  · exact layout23
  · exact layout24
  · exact layout25
  · exact layout26
  · exact layout31
  · exact layout32
  · exact False.elim (diff rfl)
  · exact layout34
  · exact layout35
  · exact layout36
  · exact layout41
  · exact layout42
  · exact layout43
  · exact False.elim (diff rfl)
  · exact layout45
  · exact layout46
  · exact layout51
  · exact layout52
  · exact layout53
  · exact layout54
  · exact False.elim (diff rfl)
  · exact layout56
  · exact layout61
  · exact layout62
  · exact layout63
  · exact layout64
  · exact layout65
  · exact False.elim (diff rfl)

/-- No actual width-ten order-eight tableau with no eight-edge output
walk can have five monochromatic interior heights, four of which have a
true singleton stage. This applies to every original assignment in the
coefficient field, including stage weights equal to zero. -/
theorem not_five_marked {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I K} {b : I→K}
    (ord : HasOrder 8 A b) (width : Fintype.card I≤10) (g : K) (nz : g≠0)
    (short : ∀ j,¬Steps (edgeMatrix A g) b 8 j) (D : Profile (edgeMatrix A g) b 7)
    (m e : Fin 6) (diff : m≠e) (clock : ℕ→K)
    (marks : ∀ r,0<r → r<7 → r≠m.val+1 → ∀ i,D.active i → D.level i=r → nodes A i=clock r)
    (cuts : ∀ r,0<r → r<7 → r≠m.val+1 → r≠e.val+1 → ∃ i,D.Alone r i) : False :=
  all_layouts_rejected m e diff g clock (marked_forces_ninth ord width g nz short D m e diff clock marks cuts)
    (actual_inputs ord g D clock _ _ marks cuts)

end RKResearch.Certified.Graded.IntegralWord.LocalRead
