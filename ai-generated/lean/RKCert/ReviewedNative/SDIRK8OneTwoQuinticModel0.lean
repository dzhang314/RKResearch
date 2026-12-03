module

public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticCoordinates
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticConstant0
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticWeight00
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticWeight01
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticWeight02
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticWeight03
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticWeight04
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticSample00
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticSample01
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticSample02
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticSample03
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticSample04
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticSample05

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
open IntegerPolyRootReplay RKCert.Portable.SDIRK8DepthSevenRealDiagonals FiveAffineQuintic
variable {K : Type*} [Field K] [CharZero K]

theorem true_quintic0 (g B : K) (rt : eval d42 g=0) :
    FiveProductClear.form (mFit g B) (fun i=>earlyQuartic g (sumA.value g) B (x g i))
        (nu g) (x g) (fixedSquare g 0) 0=powerRead (fun i=>(squareF0 i).value g) B := by
  have wh : (fun i=>36*(x g i)^0*(nu g i)^2)=(fun i=>(wSquare0 i).value g):=by
    funext i
    fin_cases i
    · exact weightSquare00 g rt
    · exact weightSquare01 g rt
    · exact weightSquare02 g rt
    · exact weightSquare03 g rt
    · exact weightSquare04 g rt
  have E:=terms_are_form (fixedSquare g 0) (x g) (nu g) (fun i=>(biasMass i).value g) (fun i=>(slopeMass i).value g) (fun i=>(uConst i).value g) (fun i=>(uSlope i).value g) B 0
  change terms (fixedSquare g 0) _ _ _ _ _ B=
    FiveProductClear.form (mFit g B) _ (nu g) (x g) (fixedSquare g 0) 0 at E
  rw [u_is_affine g B rt,wh,squareFixed0 g rt] at E
  rw [squareFixed0 g rt]
  apply E.symm.trans
  apply six_samples
  intro i
  fin_cases i
  · simpa only [Nat.cast_zero] using sampleSquare00 g rt
  · simpa only [Nat.cast_one] using sampleSquare01 g rt
  · exact sampleSquare02 g rt
  · exact sampleSquare03 g rt
  · exact sampleSquare04 g rt
  · exact sampleSquare05 g rt

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
