module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightDefectPremix
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightFrontPairBank
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticSharedExteriorPowers
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Both defect checking routes use only the three paid powers. The varying rear vector and the strict/frozen-derivative pair are explicit. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open ArchiveQ0 (a0 a1 a2 rearHop rearClock rearHead crossRead dotFour)
open IntegralWord (mass)

variable {R : Type*} [CommRing R]

def quadraticI3DefectAmps3 (d p1 p2 p3 : R) : Fin 3→R :=
  ![quadraticScaledHeadA d p2 p3,quadraticScaledHeadB d p1 p2 p3,2*quadraticScaledHeadHalfC d p1 p2 p3]

theorem quadratic_I3_defect_amps3_read (d v p1 p2 p3 : R)
    (h1 : p1=d*v) (h2 : p2=d^2*v^2) (h3 : p3=d^3*v^3) (i : Fin 3) :
    quadraticI3DefectAmps3 d p1 p2 p3 i=d^3*quadraticI3FrontHeadAmps v i := by
  fin_cases i <;> simp [quadraticI3DefectAmps3,quadraticScaledHeadA,quadraticScaledHeadB,
    quadraticScaledHeadHalfC,quadraticI3FrontHeadAmps,a0,a1,a2,h1,h2,h3] <;> ring

def quadraticI3DefectHop3 (g : R) (a : Fin 3→R) : Fin 4→R :=
  ![-g^3*a 0,g^2*(a 0-a 1),g*(a 1-a 2),a 2]

theorem quadratic_I3_defect_hop3_read (g v s : R) (i : Fin 4) :
    quadraticI3DefectHop3 g (fun j=>s*quadraticI3FrontHeadAmps v j) i=s*rearHop g v i := by
  fin_cases i <;> simp [quadraticI3DefectHop3,quadraticI3FrontHeadAmps,rearHop,a0,a1] <;> ring

def quadraticI3DefectStrict3 (g : R) (a : Fin 3→R) (j : Fin 4) : R :=
  dotFour (quadraticI3DefectHop3 g a) (fun i=>quadraticR0StrictMatrix g i j)

def quadraticI3DefectGrade3 (g : R) (a : Fin 3→R) (j : Fin 4) : R :=
  -3*g^2*a 0*(mass (j.val+2):R)+
    2*g*(a 0-a 1)*(mass (1+j.val+2):R)+(a 1-a 2)*(mass (2+j.val+2):R)

theorem quadratic_I3_defect_grade_rows_read (g v s : R) (j : Fin 4) :
    let a:=fun i=>s*quadraticI3FrontHeadAmps v i
    quadraticI3DefectStrict3 g a j=s*quadraticI3FrontStrict g v j ∧
      quadraticI3DefectGrade3 g a j=s*quadraticI3FrontMomentGradeDerivative g v j := by
  constructor
  · simp only [quadraticI3DefectStrict3,quadratic_I3_defect_hop3_read,
      quadraticI3FrontStrict,dotFour]
    ring
  · simp [quadraticI3DefectGrade3,quadraticI3FrontHeadAmps,quadraticI3FrontMomentGradeDerivative] <;> ring

def quadraticI3RightDefectMixedDot (g u q0 q1 : R) (r : Fin 4→R) : R :=
  q0*dotFour (rearClock g u) r-(g*q1)*dotFour (rearHead g u) r

theorem quadratic_I3_right_defect_mixed_dot (g u q0 q1 : R) (r : Fin 4→R) :
    quadraticI3RightDefectMixedDot g u q0 q1 r=dotFour (quadraticI3RightDefectPremix g u q0 q1) r := by
  simp only [quadraticI3RightDefectMixedDot,quadraticI3RightDefectPremix,dotFour]
  ring

theorem quadratic_I3_right_defect_grade_rows_combine (g u v l s q0 q1 : R) :
    let a:=fun i=>s*quadraticI3FrontHeadAmps v i
    let T:=quadraticI3DefectStrict3 g a
    let J:=quadraticI3DefectGrade3 g a
    dotFour (rearHop g u) T*quadraticI3RightDefectMixedDot g u (l*q0) (l*q1) J-
      dotFour (rearHop g u) J*quadraticI3RightDefectMixedDot g u (l*q0) (l*q1) T=
      l*s^2*(g*quadraticI3LeftDefectCore g v u q0 q1) := by
  have hT := funext (fun j=> (quadratic_I3_defect_grade_rows_read g v s j).1)
  have hJ := funext (fun j=> (quadratic_I3_defect_grade_rows_read g v s j).2)
  dsimp only
  simp only [hT,hJ,quadratic_I3_right_defect_mixed_dot]
  exact quadratic_I3_right_defect_premix_scaled g u v q0 q1 l s

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
