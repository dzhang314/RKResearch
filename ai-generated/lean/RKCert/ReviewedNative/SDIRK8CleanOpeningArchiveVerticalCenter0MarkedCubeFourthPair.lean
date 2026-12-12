module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MarkedCube
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0BareFourthCube
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2RawGate
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ActualSuffixZero
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! A cleared identity for the one actual moving slot-four pair.
The second peel is not a determinant calculation. Only the actual
puncture is cancelled, and that cancellation is in a domain. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Deck
open SmallProjectiveCubicCut ArchiveQ0 VerticalCenter0Peel VerticalCenter2Row0 VerticalCenter2SideZero
open VerticalCenter2Model (rawGate)

variable {R : Type*} [CommRing R]

private theorem scalar_gate_after_cube [IsDomain R] (v r0 r1 r2 r3 h0 h1 : R) (puncture : v≠0)
    (e0 : r0=v^3*h0) (e1 : r1=v^3*h1) (actual : r0*r3-r1*r2=0) :
    h0*r3=h1*r2 := by
  rw [e0,e1] at actual
  apply mul_left_cancel₀ (pow_ne_zero 3 puncture)
  linear_combination actual

theorem center_zero_cube_gate_relation [IsDomain R] (g u v h0 h1 : R) (puncture : v≠0)
    (e0 : archiveRawNormalizedR g u v 0=v^3*h0)
    (e1 : archiveRawNormalizedR g u v 1=v^3*h1) (actual : rawGate g u v=0) :
    h0*archiveRawNormalizedR g u v 3=h1*archiveRawNormalizedR g u v 2 :=
  scalar_gate_after_cube v _ _ _ _ h0 h1 puncture e0 e1 actual

private theorem pair_weight_comm (s t : R) (p : Pair R) :
    archiveScalePair s (archiveScalePair t p)=archiveScalePair t (archiveScalePair s p) := by
  cases p
  simp [archiveScalePair,mul_left_comm]

def centerZeroFurtherFourth (g u v h0 h1 : R) : Pair R :=
  archiveScalePair h0 (centerZeroFourthCubicHead g u v h0 h1)

/-- The actual new slot-four pair, cleared by R₂ and by exactly
the cube of the original puncture. Neither R₂ nor h₀ is inverted. -/
theorem center_zero_cube_fourth_pair_cleared [IsDomain R] (g u v h0 h1 : R) (puncture : v≠0)
    (e0 : archiveRawNormalizedR g u v 0=v^3*h0)
    (e1 : archiveRawNormalizedR g u v 1=v^3*h1) (actual : rawGate g u v=0) :
    let r:=archiveRawNormalizedR g u v
    archiveScalePair (r 2) (centerZeroCubeDeck g u v h0 h1 4)=
      archiveScalePair (v^3) (centerZeroFurtherFourth g u v h0 h1) := by
  let r:=archiveRawNormalizedR g u v
  let P:=centerZeroFourthCubicHead g u v h0 h1
  have relation : (r 2)*h1=h0*(r 3) :=
    (mul_comm (r 2) h1).trans (center_zero_cube_gate_relation g u v h0 h1 puncture e0 e1 actual).symm
  have bare : row0P4 g u v (r 2) (r 3)=archiveScalePair (v^3) P :=
    center_zero_bare_fourth_cubic_peel g u v h0 h1 e0 e1
  change archiveScalePair (r 2) (centerZeroCubeDeck g u v h0 h1 4)=
    archiveScalePair (v^3) (archiveScalePair h0 P)
  calc
    _=archiveScalePair (r 2) (row0P4 g u v h0 h1) := rfl
    _=row0P4 g u v ((r 2)*h0) ((r 2)*h1) := (scale_four g u v (r 2) h0 h1).symm
    _=row0P4 g u v (h0*(r 2)) (h0*(r 3)) := by rw [mul_comm (r 2) h0,relation]
    _=archiveScalePair h0 (row0P4 g u v (r 2) (r 3)) := scale_four g u v h0 (r 2) (r 3)
    _=archiveScalePair h0 (archiveScalePair (v^3) P) := congrArg (archiveScalePair h0) bare
    _=_ := pair_weight_comm h0 (v^3) P

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Deck
