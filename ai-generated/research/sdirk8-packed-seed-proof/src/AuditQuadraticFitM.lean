module

public import AuditQuadraticFitMC

@[expose] public section

namespace RKResearch.Certified.SDIRK8ACWordWitness.QuadraticFit

open IntegerPolyRootReplay IntegerPolyRootReplay.ExprGridObservation
open IntegerPolyRootReplay.Slot9Horner (P)
open IntegerPolyRootReplay.MovingCubic (part)

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem m20 : check testM (part 23 4) = true := by decide +kernel
private theorem m21 : check testM (part 27 4) = true := by decide +kernel
private theorem m22 : check testM (part 31 4) = true := by decide +kernel
private theorem m23 : check testM (part 35 4) = true := by decide +kernel
private theorem m24 : check testM (part 39 4) = true := by decide +kernel
private theorem m25 : check testM (part 43 4) = true := by decide +kernel
private theorem m26 : check testM (part 47 4) = true := by decide +kernel
private theorem m27 : check testM (part 51 4) = true := by decide +kernel
private theorem m28 : check testM (part 55 3) = true := by decide +kernel

theorem paidMRight : check testM rightM = true := by
  simp only [rightM, check_append, m20, m21, m22, m23, m24, m25, m26, m27, m28]
  rfl

theorem paidM : check testM gridM = true := by
  simp only [gridM, check_append, paidMLeft, paidMMiddle, paidMRight]
  rfl

theorem eval_Fm {K : Type*} [CommRing K] {y : K} (root : eval P y = 0) :
    Packing.read y Fm = 0 :=
  eval_of_paid root distinctM sizeM paidM

#print axioms scaleM
#print axioms eval_Fm
end RKResearch.Certified.SDIRK8ACWordWitness.QuadraticFit
