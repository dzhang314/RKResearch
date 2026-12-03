module

public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticCoordinates
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticConstant1
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticWeight10
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticWeight11
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticWeight12
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticWeight13
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticWeight14
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticSample10
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticSample11
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticSample12
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticSample13
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticSample14
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticSample15

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
open IntegerPolyRootReplay RKCert.Portable.SDIRK8DepthSevenRealDiagonals FiveAffineQuintic
variable {K : Type*} [Field K] [CharZero K]

theorem true_quintic1 (g B : K) (rt : eval d42 g=0) :
    FiveProductClear.form (mFit g B) (fun i=>earlyQuartic g (sumA.value g) B (x g i))
        (nu g) (x g) (fixedSquare g 1) 1=powerRead (fun i=>(squareF1 i).value g) B := by
  have wh : (fun i=>36*(x g i)^1*(nu g i)^2)=(fun i=>(wSquare1 i).value g):=by
    funext i
    fin_cases i
    · exact weightSquare10 g rt
    · exact weightSquare11 g rt
    · exact weightSquare12 g rt
    · exact weightSquare13 g rt
    · exact weightSquare14 g rt
  have E:=terms_are_form (fixedSquare g 1) (x g) (nu g) (fun i=>(biasMass i).value g) (fun i=>(slopeMass i).value g) (fun i=>(uConst i).value g) (fun i=>(uSlope i).value g) B 1
  change terms (fixedSquare g 1) _ _ _ _ _ B=
    FiveProductClear.form (mFit g B) _ (nu g) (x g) (fixedSquare g 1) 1 at E
  rw [u_is_affine g B rt,wh,squareFixed1 g rt] at E
  rw [squareFixed1 g rt]
  apply E.symm.trans
  apply six_samples
  intro i
  fin_cases i
  · simpa only [Nat.cast_zero] using sampleSquare10 g rt
  · simpa only [Nat.cast_one] using sampleSquare11 g rt
  · exact sampleSquare12 g rt
  · exact sampleSquare13 g rt
  · exact sampleSquare14 g rt
  · exact sampleSquare15 g rt

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
