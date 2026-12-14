module

public import AuditSDIRK8CenteredMomentCross

@[expose] public section

namespace RKResearch.Certified.SDIRK8ACWordWitness.CenteredF

open IntegerPolyRootReplay

/-- The labels are in physical head order; the two fixed roots are
the other two fixed head labels, with center offsets 26, 104, 182. -/
def fixedRoots (i : Fin 3) : Int × Int :=
  if i.val = 0 then (104,182) else if i.val = 1 then (26,182) else (26,104)

def fixedObservation (i : Fin 3) : OtherData.Observation :=
  if i.val = 0 then OtherData.q0 else if i.val = 1 then OtherData.q1 else OtherData.q2

def fixedExpr (i : Fin 3) : Packing.Expr :=
  let (j,k) := fixedRoots i
  momentExpr (fixedA j k) (fixedB j k) sigmaValue.residue OtherData.sigmaTap
    (some (OtherData.piTap,piValue.residue,fixedC j k))

def fixedGate (i : Fin 3) : Prop :=
  PackedExprObservation.check 960 P (fixedExpr i) (fixedObservation i).quotient
    (fixedObservation i).residue (fixedObservation i).localScale

/-- Both checks are ordinary integer identities. The d^8 restoration
uses multiplication, even in rings where d could vanish. -/
theorem fixed_tap_scales_checked :
    dInt^2 * OtherData.sigmaTap = lambdaInt*sigmaValue.content ∧
    dInt^4 * OtherData.piTap = lambdaInt*piValue.content := by
  decide +kernel

theorem eval_fixed_normalized {K : Type*} [CommRing K] {y : K}
    (root : eval P y = 0) (i : Fin 3) (paid : fixedGate i) :
    let (j,k) := fixedRoots i
    (lambdaInt : K)*eval (fixedA j k) y -
      (OtherData.sigmaTap : K)*(eval sigmaValue.residue y*eval (fixedB j k) y) +
      (OtherData.piTap : K)*(eval piValue.residue y*eval (fixedC j k) y) +
      (spotInt : K)*eval IntegerGuard.ld y =
        ((fixedObservation i).localScale : K)*eval (fixedObservation i).residue y := by
  cases h : fixedRoots i with
  | mk j k =>
    have hp : PackedExprObservation.check 960 P
      (momentExpr (fixedA j k) (fixedB j k) sigmaValue.residue OtherData.sigmaTap
        (some (OtherData.piTap,piValue.residue,fixedC j k))) (fixedObservation i).quotient
      (fixedObservation i).residue (fixedObservation i).localScale := by
      simpa only [fixedGate, fixedExpr, h] using paid
    simpa only [readExtra] using eval_moment root hp

end RKResearch.Certified.SDIRK8ACWordWitness.CenteredF
