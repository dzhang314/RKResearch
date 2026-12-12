module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2TerminalClockFactor
import Mathlib.Tactic.Ring

@[expose] public section

/-! The center-zero clock block uses y², not q². Its sign is
relative to the same increasing X-gap convention as the paid
clock factor, and its trace takes only the three opening pairs.
No word, determinant value, or finite unit is computed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Deck
open SmallProjectiveCubicCut ArchiveQ0 VerticalCenter2Suffix
open VerticalCenter2Row0 (row0P2)

variable {R : Type*} [CommRing R]

def centerZeroClockA (x U : R) : R :=
  archiveForwardP (archiveCleanForwardNumerator U) 1 x

def centerZeroClockB (x U : R) : R :=
  -(30*x^2+2*(15*U-42)*x+3*(10-4*U))

def centerZeroClockRow (x U ε : R) (p : Pair R) : Fin 3→R :=
  let q:=x*p.z
  let y:=p.z-p.x
  ![archiveForwardP (archiveCleanForwardNumerator U) p.x q,ε*q*y^2,ε*y^3]

def centerZeroClockTrace (x U : R) (p : Fin 3→Pair R) : R :=
  let z (i : Fin 3):=(p i).z
  let y (i : Fin 3):=(p i).z-(p i).x
  centerZeroClockA x U*(y 0*y 1*z 2+y 0*z 1*y 2+z 0*y 1*y 2)+
    centerZeroClockB x U*(y 0*y 1*y 2)

/-- Independent of the suffix and of all local-ring assumptions. -/
theorem center_zero_clock_det_factor (x U ε : R) (p : Fin 3→Pair R) :
    incidenceDet (fun i=>centerZeroClockRow x U ε (p i))=
      -(ε^2*x)*centerTwoClockDelta p*centerZeroClockTrace x U p := by
  simp [incidenceDet,centerZeroClockRow,centerZeroClockTrace,centerZeroClockA,centerZeroClockB,
    archiveForwardP,archiveCleanForwardNumerator,centerTwoClockDelta,centerTwoClockGap]
  ring

def centerZeroShortClockTrace (x U r₂ r₃ : R) : R :=
  let y₀:=1-x*(1+U)
  let y₁:=1-x*(1+2*U)
  let y₂:=r₂-x*(rearGuard U*r₃+(3-U)*r₂)
  centerZeroClockA x U*r₂*y₀*y₁+
    y₂*(centerZeroClockA x U*(y₀+y₁)+centerZeroClockB x U*y₀*y₁)

/-- The trace reads only the pre-scaled second opening pair.
The displayed factor N is the same scalar in the exact deck read,
with the negative sign kept in the determinant prefactor. -/
theorem center_zero_cleared_clock_trace (x U N r₂ r₃ : R) :
    let p₀ : Pair R:=⟨x*(1+U),1⟩
    let p₁ : Pair R:=⟨x*(1+2*U),1⟩
    let p₂:=row0P2 x U (N*r₂) (N*r₃)
    centerZeroClockTrace x U ![p₀,p₁,p₂]=N*centerZeroShortClockTrace x U r₂ r₃ := by
  simp [centerZeroClockTrace,centerZeroShortClockTrace,row0P2,cut]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Deck
