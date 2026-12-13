module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleLeftMass
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortRightSwap
import Mathlib.Tactic.Ring

@[expose] public section

/-! The transposed clock coordinate separates into the already
needed mass projection and a shorter signed defect. The formal
graded derivative freezes the three head coefficients. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open ArchiveQ0 (a0 a1 a2 wedge)
open ArchiveQ0.ExteriorPencil (Kernels)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (W)
open IntegralWord (mass)

variable {R : Type*} [CommRing R]

/-- Formal grading derivative of M₂: differentiate only the
explicit powers of g, holding A(v), B(v), C(v) constant. -/
def quadraticI3FrontMomentGradeDerivative (g v : R) (j : Fin 4) : R :=
  let A:=a0 (1:R) v
  let B:=a1 (1:R) v
  let C:=a2 v
  3*(-(g^2)*A)*(mass (0+j.val+2):R)+
    2*(g*(A-B))*(mass (1+j.val+2):R)+(B-C)*(mass (2+j.val+2):R)

def quadraticI3LeftDefectWeight (g v : R) : Kernels R :=
  wedge (quadraticI3FrontStrict g v) (quadraticI3FrontMomentGradeDerivative g v)

def quadraticI3LeftDefectPairDot (g v : R) (p : Kernels R) : R :=
  ArchiveQ0.ExteriorPencil.contract (fun i j=>p i j*quadraticI3LeftDefectWeight g v i j)

def quadraticI3LeftDefectCore (g v u q0 qDiv : R) : R :=
  q0*quadraticI3LeftDefectPairDot g v (quadraticI3RearClockDeflated g (quadraticI3RearPairs u))-
  qDiv*quadraticI3LeftDefectPairDot g v (W g u)

private theorem i3_deflated_clock_grade (g v : R) (j : Fin 4) :
    quadraticI3FrontClockDeflated g v j=
      4*quadraticI3FrontMomentVector g v 1 j-quadraticI3FrontMomentGradeDerivative g v j := by
  simp only [quadraticI3FrontClockDeflated,quadraticI3FrontMomentVector,
    quadraticR0MassMatrix,quadraticI3FrontMomentGradeDerivative] <;> ring

theorem quadratic_I3_left_front_clock_mass_defect (g v : R) (i j : Fin 4) :
    quadraticI3LeftFrontWeight g v i j=
      4*quadraticI3LeftMassWeight g v i j-quadraticI3LeftDefectWeight g v i j := by
  simp only [quadraticI3LeftFrontWeight,quadraticI3LeftMassWeight,quadraticI3LeftDefectWeight,
    wedge,i3_deflated_clock_grade,quadratic_I3_front_strict_moment_difference]
  ring

theorem quadratic_I3_left_clock_dot_mass_defect (g v : R) (p : Kernels R) :
    quadraticI3LeftPairDot g v p=4*quadraticI3LeftMassPairDot g v p-quadraticI3LeftDefectPairDot g v p := by
  simp only [quadraticI3LeftPairDot,quadraticI3LeftMassPairDot,quadraticI3LeftDefectPairDot,
    ArchiveQ0.ExteriorPencil.contract,quadratic_I3_left_front_clock_mass_defect]
  ring

theorem quadratic_I3_left_core_mass_defect (g v u q0 qDiv : R) :
    quadraticI3LeftCore g v u q0 qDiv=
      4*quadraticI3LeftMassCore g v u q0 qDiv-quadraticI3LeftDefectCore g v u q0 qDiv := by
  simp only [quadraticI3LeftCore,quadraticI3LeftMassCore,quadraticI3LeftDefectCore,
    quadratic_I3_left_clock_dot_mass_defect]
  ring

theorem quadratic_I3_short_right_mass_defect (u v : R[X]) (q : Fin 4→R[X]) (h1 : (q 1).coeff 0=0) :
    let P:=quadraticI3LeftMassCore X v u (q 0) (q 1).divX
    let F:=quadraticI3LeftDefectCore X v u (q 0) (q 1).divX
    let p:=quadraticI3ShortDeck u v q 4
    p.z=P ∧ p.x=(1-4*(X:R[X]))*P+(X:R[X])*F := by
  let P:=quadraticI3LeftMassCore X v u (q 0) (q 1).divX
  let F:=quadraticI3LeftDefectCore X v u (q 0) (q 1).divX
  let p:=quadraticI3ShortDeck u v q 4
  have hq : ((quadraticI3SwapCofactors q) 2).coeff 0=0 := h1
  have hz : p.z=P :=
    (quadratic_I3_short_right_z_swap u v q).trans (quadratic_I3_short_deck_left_z v u (quadraticI3SwapCofactors q) hq)
  change p.z=P ∧ p.x=(1-4*(X:R[X]))*P+(X:R[X])*F
  refine ⟨hz,?_⟩
  change (quadraticI3ShortDeck u v q 4).x=_
  rw [quadratic_I3_short_right_x_of_swap u v q h1,quadratic_I3_left_core_mass_defect]
  change p.z-(X:R[X])*(4*P-F)=_
  rw [hz]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
