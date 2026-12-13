module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortRightMassDefect
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveExteriorPencil
import Mathlib.Tactic.Ring

@[expose] public section

/-! One premixed pair for the graded right defect, with its extra time factor retained. The frozen grade derivative is not a derivative of the curve. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open ArchiveQ0 (rearHop rearClock rearHead crossRead dotFour wedge)
open ArchiveQ0.ExteriorPencil (contract cross_contract view)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (W scaleKernel)

variable {R : Type*} [CommRing R]

def quadraticI3RightDefectPremix (g u a b : R) (i : Fin 4) : R :=
  a*rearClock g u i-(g*b)*rearHead g u i

theorem quadratic_I3_right_defect_premix (g u v a b : R) :
    crossRead (rearHop g u) (quadraticI3RightDefectPremix g u a b)
      (quadraticI3FrontStrict g v) (quadraticI3FrontMomentGradeDerivative g v)=
      g*quadraticI3LeftDefectCore g v u a b := by
  let h:=rearHop g u
  let T:=quadraticI3FrontStrict g v
  let J:=quadraticI3FrontMomentGradeDerivative g v
  have clock : crossRead h (rearClock g u) T J=
      g*quadraticI3LeftDefectPairDot g v (quadraticI3RearClockDeflated g (quadraticI3RearPairs u)) := by
    rw [cross_contract]
    change contract (fun i j=>view (rearHop g u) (rearClock g u) i j*wedge T J i j)=_
    rw [quadratic_I3_rear_clock_exterior]
    simp only [contract,scaleKernel,quadraticI3LeftDefectPairDot,quadraticI3LeftDefectWeight,T,J]
    ring
  have head : crossRead h (rearHead g u) T J=quadraticI3LeftDefectPairDot g v (W g u) :=
    cross_contract h (rearHead g u) T J
  have linear : crossRead h (quadraticI3RightDefectPremix g u a b) T J=
      a*crossRead h (rearClock g u) T J-(g*b)*crossRead h (rearHead g u) T J := by
    simp only [crossRead,dotFour,quadraticI3RightDefectPremix]
    ring
  change crossRead h (quadraticI3RightDefectPremix g u a b) T J=_
  rw [linear,clock,head,quadraticI3LeftDefectCore]
  ring

theorem quadratic_I3_right_defect_premix_scaled (g u v a b l s : R) :
    crossRead (rearHop g u) (quadraticI3RightDefectPremix g u (l*a) (l*b))
      (fun j=>s*quadraticI3FrontStrict g v j) (fun j=>s*quadraticI3FrontMomentGradeDerivative g v j)=
      l*s^2*(g*quadraticI3LeftDefectCore g v u a b) := by
  have e:=quadratic_I3_right_defect_premix g u v a b
  rw [←e]
  simp only [crossRead,dotFour,quadraticI3RightDefectPremix]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
