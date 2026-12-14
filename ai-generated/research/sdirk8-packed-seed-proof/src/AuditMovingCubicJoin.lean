module

public import AuditMovingCubic
public import AuditCubicReadoutsJoin
import all AuditSDIRK8CondensedCubic

public section

/-! Physical reads only. Transfer the checked integer equality at a selector
root to the constructor's scaled cubic, without any extra nonzero condition. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.CubicCoeffGate

open IntegerPolyRootReplay (eval)
open IntegerPolyRootReplay.RationalResidue (qEval)
open IntegerPolyRootReplay.MovingCubic (out s4 k4 s6 k6 paid4 paid5 paid6)
open ConstructorInternal (clocks vecAt)

variable {K : Type*} [Field K] [CharZero K] {y : K}

theorem movingRead (root : eval P y = 0) (i : Fin 10) {s k : Int}
    (paid : IntegerPolyRootReplay.MovingCubic.Paid i.val s k) :
    (out i.val s k).read y = 29160*CondensedCubic.headScale K*(IntegerGuard.D : K)^6*
      (qEval ConstructorInternal.ell y*CondensedCubic.vanishing 1 (qEval aSeed y))*
      (selectedDefectNumerator y).eval (qEval (vecAt clocks i.val) y) :=
  (IntegerPolyRootReplay.MovingCubic.eval_of_paid root paid).trans
    ((CondensedCubic.sharedCubicRead (coefficients root) _).trans
      (CondensedCubic.eval_scaledCubicRead_atClock root i))

theorem slot4 (root : eval P y = 0) :
    (out 4 s4 k4).read y = 29160*CondensedCubic.headScale K*(IntegerGuard.D : K)^6*
      (qEval ConstructorInternal.ell y*CondensedCubic.vanishing 1 (qEval aSeed y))*
      (selectedDefectNumerator y).eval (qEval (vecAt clocks 4) y) :=
  movingRead root 4 paid4

theorem slot5 (root : eval P y = 0) :
    (out 5 s4 k4).read y = 29160*CondensedCubic.headScale K*(IntegerGuard.D : K)^6*
      (qEval ConstructorInternal.ell y*CondensedCubic.vanishing 1 (qEval aSeed y))*
      (selectedDefectNumerator y).eval (qEval (vecAt clocks 5) y) :=
  movingRead root 5 paid5

theorem slot6 (root : eval P y = 0) :
    (out 6 s6 k6).read y = 29160*CondensedCubic.headScale K*(IntegerGuard.D : K)^6*
      (qEval ConstructorInternal.ell y*CondensedCubic.vanishing 1 (qEval aSeed y))*
      (selectedDefectNumerator y).eval (qEval (vecAt clocks 6) y) :=
  movingRead root 6 paid6

#print axioms slot4
#print axioms slot5
#print axioms slot6
end RKResearch.Certified.SDIRK8ACWordWitness.CubicCoeffGate
