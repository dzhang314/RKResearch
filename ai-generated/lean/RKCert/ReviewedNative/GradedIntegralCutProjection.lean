module

public import RKCert.ReviewedNative.GradedIntegralCutTensors

@[expose] public section
/-! Discharge the genuine projective elimination using only relations
known at the four original clocks. No leading coefficients, determinants
of moving pairs, or numerical clock differences are inverted. -/
namespace RKResearch.Certified.Graded.IntegralWord
open SmallProjectiveCubicCut
variable {R : Type*} [CommRing R]

def base : Line R := ⟨p0,p1⟩
def fromBase (g : R) (a j : ℕ) := moveLine (matrixBi (bil g a j)) base
def fromLast (g : R) (a k d : ℕ) := moveLine (matrixBi (bil g k d)).flip (fromBase g a d)
def firstCubic (g : R) (a l d : ℕ) :=
  cubic (rightTri g a l d) base (fromBase g a l) (fromBase g a d)
def secondCubic (g : R) (a k d : ℕ) :=
  cubic (leftTri g a k d) base (fromLast g a k d) (fromBase g a d)
def projection (g : R) (a k l d : ℕ) : R :=
  (bezout (firstCubic g a l d) (secondCubic g a k d)).det

theorem base_eval (x : R) : base.eval x=⟨x,1⟩ := by simp [base,Line.eval,p0,p1]

theorem projection_zero (g : R) (a k l d : ℕ) (x y z w : R)
    (ac : bil g a l ⟨x,1⟩ ⟨z,1⟩=0) (ad : bil g a d ⟨x,1⟩ ⟨w,1⟩=0)
    (bd : bil g k d ⟨y,1⟩ ⟨w,1⟩=0)
    (acd : rightTri g a l d ⟨x,1⟩ ⟨z,1⟩ ⟨w,1⟩=0)
    (abd : leftTri g a k d ⟨x,1⟩ ⟨y,1⟩ ⟨w,1⟩=0) : projection g a k l d=0 := by
  have initial : (base.eval x).fits x := by rw [base_eval];exact (one_mul x).symm
  have cgood : ((fromBase g a l).eval x).fits z := by
    rw [fromBase,moving_eval]
    exact Bi.move_fits _ (((bil_hom g a l).coefficients _ _).symm.trans ac) initial
  have dgood : ((fromBase g a d).eval x).fits w := by
    rw [fromBase,moving_eval]
    exact Bi.move_fits _ (((bil_hom g a d).coefficients _ _).symm.trans ad) initial
  have kgood : ((fromLast g a k d).eval x).fits y := by
    rw [fromLast,moving_eval]
    apply Bi.move_fits _ _ dgood
    rw [Bi.flip_eval,← (bil_hom g k d).coefficients,bd]
  apply bezout_det_of_common_root _ _ x
  · rw [firstCubic,← (rightTri_hom g a l d).coefficients]
    exact (rightTri_hom g a l d).scales initial cgood dgood acd
  · rw [secondCubic,← (leftTri_hom g a k d).coefficients]
    exact (leftTri_hom g a k d).scales initial kgood dgood abd

end RKResearch.Certified.Graded.IntegralWord
