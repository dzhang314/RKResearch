module

public import AuditQuadraticFitMJoin
public import AuditSDIRK8ReflectedNodal
import all AuditSDIRK8LegacyL

public section

namespace RKResearch.Certified.SDIRK8ACWordWitness.QuadraticFit

open IntegerPolyRootReplay (eval)
open IntegerPolyRootReplay.RationalResidue (qEval)
open ConstructorInternal (clocks vecAt factorHeads z)
open CenteredF (headCenter)
open IntegerGuard (D)

variable {K : Type*} [Field K] [CharZero K] {y : K}

theorem head_physical (y : K) (i : Fin 5) :
    headCenter y i = (D : K)*ReflectedNodal.centered
      (fun k => qEval (vecAt clocks k.val) y) (qEval z y) i := by
  rw [headCenter, LegacyRead.legacy_head_scale y i, LegacyRead.legacy_z_scale y,
    mul_left_comm (2 : K) (D : K)]
  exact (mul_sub (D : K) _ _).symm

private theorem reorder {L : Type*} [CommRing L] (g D x l v : L) :
    g*(D*x)*l*v = x*l*(g*D*v) := by ac_rfl

/-- Reused at all five heads. The factor D² belongs inside t, not outside. -/
theorem physical_fit {i : Fin 5}
    (h : J y * R y * selectedDoubleDefectNumerator y i =
      (γ : K)*headCenter y i*qEval (vecAt factorHeads.2 i.val) y*t y ((headCenter y i)^2)) :
    J y * R y * selectedDoubleDefectNumerator y i =
      selectedDoubleDefectDenominator y i *
        ((γ : K)*(D : K)*t y ((D : K)^2*selectedDoubleDefectSquare y i)) := by
  rw [h, head_physical y i, mul_pow]
  exact reorder _ _ _ _ _

theorem physical_fitA (root : eval P y = 0) :
    J y * R y * selectedDoubleDefectNumerator y 3 =
      selectedDoubleDefectDenominator y 3 *
        ((γ : K)*(D : K)*t y ((D : K)^2*selectedDoubleDefectSquare y 3)) :=
  physical_fit (i := 3) (pointA root)

theorem physical_fitM (root : eval P y = 0) :
    J y * R y * selectedDoubleDefectNumerator y 4 =
      selectedDoubleDefectDenominator y 4 *
        ((γ : K)*(D : K)*t y ((D : K)^2*selectedDoubleDefectSquare y 4)) :=
  physical_fit (i := 4) (pointM root)

#print axioms physical_fitA
#print axioms physical_fitM
end RKResearch.Certified.SDIRK8ACWordWitness.QuadraticFit
