module

public import AuditFixedCubic
public import AuditCubicReadoutsJoin
import all AuditSDIRK8CondensedCubic

public section

/-! Identify the two new integer observations with the scaled evaluations
of the selected defect numerator. The root hypothesis is the only input. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.CubicCoeffGate

open IntegerPolyRootReplay
open IntegerPolyRootReplay.RationalResidue (qEval)
open IntegerPolyRootReplay.FixedCubic
open ConstructorInternal (clocks vecAt)
open IntegerGuard (atClock)

variable {K : Type*} [Field K] [CharZero K] {y : K}

private theorem fixedRead (root : eval P y = 0) (i : Fin 10) (j k : Int)
    (hc : scale (clock j).content (clock j).residue = atClock i.val)
    (paid : FixedCubic.Paid j k) :
    (out j k).read y = 29160*CondensedCubic.headScale K*(IntegerGuard.D : K)^6*
      (qEval ConstructorInternal.ell y*CondensedCubic.vanishing 1 (qEval aSeed y))*
      (selectedDefectNumerator y).eval (qEval (vecAt clocks i.val) y) := by
  have ht : (clock j).read y = eval (atClock i.val) y :=
    congrArg (fun p => eval p y) hc
  exact (CondensedCubic.fixedPackedRead root (coefficients root) i (clock j) (out j k)
    k (FixedCubic.guess j k).1 rfl ht rfl paid).trans (CondensedCubic.eval_scaledCubicRead_atClock root i)

theorem slot7 (root : eval P y = 0) :
    (out 91 274625).read y = 29160*CondensedCubic.headScale K*(IntegerGuard.D : K)^6*
      (qEval ConstructorInternal.ell y*CondensedCubic.vanishing 1 (qEval aSeed y))*
      (selectedDefectNumerator y).eval (qEval (vecAt clocks 7) y) :=
  fixedRead root 7 91 274625 (by decide +kernel) paid7

theorem slot8 (root : eval P y = 0) :
    (out 52 140608).read y = 29160*CondensedCubic.headScale K*(IntegerGuard.D : K)^6*
      (qEval ConstructorInternal.ell y*CondensedCubic.vanishing 1 (qEval aSeed y))*
      (selectedDefectNumerator y).eval (qEval (vecAt clocks 8) y) :=
  fixedRead root 8 52 140608 (by decide +kernel) paid8

#print axioms slot7
#print axioms slot8
end RKResearch.Certified.SDIRK8ACWordWitness.CubicCoeffGate
