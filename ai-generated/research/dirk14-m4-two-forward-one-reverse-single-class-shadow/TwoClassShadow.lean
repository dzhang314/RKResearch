module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M4TwoClassShadow

open Lean.Grind

variable {K : Type} [CommRing K]

theorem offClockCalibration (g s p omega b model : K)
    (h : (g+s*p)*b=s*omega) (hu : model=omega-p*b) :
    g*b=s*model := by grind only

theorem chooseOneActualClass (u0 u1 f0 f1 t : K)
    (det : f1*u0-f0*u1 ≠ 0) (cancelOther : f0+t*u0=0) :
    f1+t*u1 ≠ 0 := by
  intro both
  have h0 := congrArg (fun z : K => z*u1) cancelOther
  have h1 := congrArg (fun z : K => z*u0) both
  have ht : f1*u0-f0*u1=0 := by grind only
  exact det ht

theorem shadowBandDegrees :
    4+2=(6:Nat) ∧ 5+1=6 ∧ 6+2=8 ∧ 7+2=9 := by decide

end RKResearch.DIRK14.M4TwoClassShadow

#print axioms RKResearch.DIRK14.M4TwoClassShadow.offClockCalibration
#print axioms RKResearch.DIRK14.M4TwoClassShadow.chooseOneActualClass
