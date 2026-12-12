module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalClockSlots
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveExteriorPencil
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact factorization of the two stock middle reads into
one reused push per kernel and a short row dot. The scalar
center rear has precisely two supported slots, 1 and 2. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open SmallProjectiveCubicCut ArchiveQ0 ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.ReducedDeck

variable {R : Type*} [CommRing R]

def i38DeckMomentKind : Fin 3→MomentSlot := ![.mass,.clock,.strict]

def i38CenterRearTwo (g n d : R) : Bool→Fin 2→R
  | false=>![-2*g^2,2*g]
  | true=>![-2*g*n,4*g*d]

theorem i38_center_rear_form_support (g n d : R) (b : Bool) :
    historicalForms g (1:R) n d b=![0,i38CenterRearTwo g n d b 0,i38CenterRearTwo g n d b 1,0] := by
  funext i
  cases b <;> fin_cases i <;>
    simp [historicalForms,historicalHead,historicalHop,historicalClock,i38CenterRearTwo] <;> ring

theorem i38_center_left_table_push (g u n m d : R) (s : MomentSlot) (b : Bool) :
    historicalTable g u (1:R) s ⟨n,d⟩ ⟨m,d⟩ b false=
      (i38CenterRearTwo g m d b 0)*
        (leftPush (historicalKernel g s) (historicalForms g u n d false) 1)+
      (i38CenterRearTwo g m d b 1)*
        (leftPush (historicalKernel g s) (historicalForms g u n d false) 2) := by
  change dotFour (historicalForms g (1:R) m d b)
    (leftPush (historicalKernel g s) (historicalForms g u n d false))=_
  rw [i38_center_rear_form_support]
  simp [dotFour]

theorem i38_center_right_table_push (g u v n m d : R) (s : MomentSlot) (b : Bool) :
    historicalTable g u v s ⟨n,d⟩ ⟨m,d⟩ false b=
      dotFour (historicalForms g u n d b)
        (push (historicalKernel g s) (historicalForms g v (0:R) (0:R) false)) := by
  change entry (historicalKernel g s) (historicalForms g u n d b)
    (historicalForms g v (0:R) (0:R) false)=_
  exact entry_push _ _ _

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
