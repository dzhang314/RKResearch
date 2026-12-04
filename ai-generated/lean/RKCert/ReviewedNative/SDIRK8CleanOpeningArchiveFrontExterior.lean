module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveQ0Factor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The first slot acts on the ordinary divided-monomial head.
The coefficient pattern agrees with the rear head, but this
calculation applies the clock without the rear reflection. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveQ0.FrontSlot
open SmallProjectiveCubicCut RegularClock IntegralWord

variable {R : Type*} [CommRing R]

def wordBasis (g : R) (w : List (Option R)) (i j : Fin 4) : R :=
  readTerminal g (w.map affine) (basisMoment j) i.val

def frontForm (g u : R) : Fin 3→Fin 4→R
  | 0=>rearHop g u
  | 1=>rearClock g u
  | _=>rearHead g u

private theorem preRead_head (g u : R) (w : List (Option (Pair R))) (j : Fin 4) :
    preRead g u w j=dotFour (rearHead g u)
      (fun i=>readTerminal g w (basisMoment j) i.val) := by
  simp only [preRead,headWord,hopWord,List.cons_append,List.nil_append,readTerminal,
    mul_one,dotFour]
  change _=
    a0 g u*readTerminal g w (basisMoment j) 0+
    a1 g u*readTerminal g w (basisMoment j) 1+
    a2 u*readTerminal g w (basisMoment j) 2+0*readTerminal g w (basisMoment j) 3
  unfold a0 a1 a2
  ring

/-- The ordinary slot pair is the strict hop and the clock, not
their reflected counterparts. This equality uses only word algebra. -/
theorem front_slot_read (g u : R) (w : List (Option R)) (i : Fin 3) (j : Fin 4) :
    slotRead g u w i j=dotFour (frontForm g u i) (fun k=>wordBasis g w k j) := by
  let t:=w.map affine
  let f:=basisMoment (R:=R) j
  fin_cases i
  · change preRead g u (none::t) j=dotFour (rearHop g u) (fun k=>readTerminal g t f k.val)
    rw [preRead_head]
    change a0 g u*(readTerminal g t f 1-g*readTerminal g t f 0)+
      a1 g u*(readTerminal g t f 2-g*readTerminal g t f 1)+
      a2 u*(readTerminal g t f 3-g*readTerminal g t f 2)+0*readTerminal g (none::t) f 3=
      (-g*a0 g u)*readTerminal g t f 0+(a0 g u-g*a1 g u)*readTerminal g t f 1+
      (a1 g u-g*a2 u)*readTerminal g t f 2+a2 u*readTerminal g t f 3
    ring
  · change preRead g u (some ⟨0,1⟩::t) j=dotFour (rearClock g u) (fun k=>readTerminal g t f k.val)
    rw [preRead_head]
    simp [dotFour,rearHead,rearClock,readTerminal,t,f]; ring
  · change preRead g u t j=dotFour (rearHead g u) (fun k=>readTerminal g t f k.val)
    exact preRead_head g u t j

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveQ0.FrontSlot
