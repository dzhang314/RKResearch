module

public import RKCert.ReviewedNative.GradedIntegralCutProjection

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord
open SmallProjectiveCubicCut
variable {R : Type*} [CommRing R]

/-- In the genuine first physical clock the first cubic itself vanishes.
A vanished reconstructed pair still fits its original finite clock, so
this implication keeps all singular transfer matrices. -/
theorem right_cubic_vanishes (g : R) (a l d : ℕ) (x z w : R)
    (ac : bil g a l ⟨x,1⟩ ⟨z,1⟩=0) (ad : bil g a d ⟨x,1⟩ ⟨w,1⟩=0)
    (acd : rightTri g a l d ⟨x,1⟩ ⟨z,1⟩ ⟨w,1⟩=0) :
    (firstCubic g a l d).eval x=0 := by
  have initial : (base.eval x).fits x:=by rw [base_eval];exact (one_mul x).symm
  have cgood : ((fromBase g a l).eval x).fits z:=by
    rw [fromBase,moving_eval]
    exact Bi.move_fits _ (((bil_hom g a l).coefficients _ _).symm.trans ac) initial
  have dgood : ((fromBase g a d).eval x).fits w:=by
    rw [fromBase,moving_eval]
    exact Bi.move_fits _ (((bil_hom g a d).coefficients _ _).symm.trans ad) initial
  rw [firstCubic,← (rightTri_hom g a l d).coefficients]
  exact (rightTri_hom g a l d).scales initial cgood dgood acd

end RKResearch.Certified.Graded.IntegralWord
