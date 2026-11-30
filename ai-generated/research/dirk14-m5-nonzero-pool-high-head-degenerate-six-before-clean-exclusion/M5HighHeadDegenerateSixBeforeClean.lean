module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5HighHeadDegenerateSixBeforeClean

open Lean.Grind

theorem splitSyntheticTap {K : Type} [CommRing K]
    (s0 s1 clean head P : K)
    (unit : clean+head=s0) (value : head*P=s1)
    (f g : K) :
    (clean+head)*f+(head*P)*g=s0*f+s1*g := by
  grind only

theorem forwardResidueCleared {K : Type} [CommRing K]
    (kf kb kq rho theta L P U scale kappa : K)
    (hull : kf*kb=(rho-theta)*kq)
    (reverse : kb=scale*U)
    (residue : L*P*kq=kappa) :
    kf*(scale*L*P*U)=(rho-theta)*kappa := by
  calc
    kf*(scale*L*P*U)=(kf*kb)*(L*P) := by rw [reverse]; grind only
    _=((rho-theta)*kq)*(L*P) := by rw [hull]
    _=(rho-theta)*kappa := by grind only

theorem cancelCommonScale {K : Type} [Field K]
    (u v : K) (hu : u≠0) (h : u*v=0) :
    v=0 := by
  have inv : u*u⁻¹=1 := Field.mul_inv_cancel hu
  calc
    v=(u*v)*u⁻¹ := by grind only
    _=0 := by rw [h]; grind only

end RKResearch.DIRK14.M5HighHeadDegenerateSixBeforeClean

#print axioms RKResearch.DIRK14.M5HighHeadDegenerateSixBeforeClean.forwardResidueCleared
#print axioms RKResearch.DIRK14.M5HighHeadDegenerateSixBeforeClean.cancelCommonScale
