module

public import Mathlib.Tactic.Ring.Basic

/-! The paid universal beta coefficient of a genuine forward star. -/

@[expose] public section
namespace RKCert.Research.SDIRKEightDirtySevenBothSingletonMixedDisjointStarEnd

theorem universal_star_beta {R : Type*} [CommRing R]
    (y z f beta sigma lam C W : R) (hf : 2*f=1+z)
    (hs : 2*sigma=2*lam*C+beta) :
    2*(lam*W-beta*f+sigma*(y^2-2*y+z)) =
      2*lam*(W+C*(y^2-2*y+z))+beta*(y^2-2*y-1) := by
  calc
    2*(lam*W-beta*f+sigma*(y^2-2*y+z)) =
        2*lam*W-beta*(2*f)+(2*sigma)*(y^2-2*y+z) := by ring1
    _ = _ := by rw [hf,hs]; ring1

end RKCert.Research.SDIRKEightDirtySevenBothSingletonMixedDisjointStarEnd
