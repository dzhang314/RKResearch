module

public import RKCert.ReviewedNative.SDIRK8NineQuint1D12Multiplier1
public import RKCert.ReviewedNative.SDIRK8NineQuint1D12Sample10
public import RKCert.ReviewedNative.SDIRK8NineQuint1D12Sample11
public import RKCert.ReviewedNative.SDIRK8NineQuint1D12Sample12
public import RKCert.ReviewedNative.SDIRK8NineQuint1D12Sample13
public import RKCert.ReviewedNative.SDIRK8NineQuint1D12Sample14
public import RKCert.ReviewedNative.SDIRK8NineQuint1D12Sample15
public import RKCert.ReviewedNative.SDIRK8NineQuint1D12Sample16
public import RKCert.ReviewedNative.SDIRK8NineOriginalSampleTransfer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame1D12
open ThreeClocks DepthEight.LostHead DepthEight.ShortFace OrientedPencil IntegerPolyRootReplay QuadraticPackedRead

open OriginalMarkFit MarkedQuadrature MarkedQuadrature.NineFit SixAffineProducts
variable {K : Type*} [Field K] [CharZero K] {g y z : K}

theorem curve_1 (p : Section pencilTwelve1 law yr g y z) (t : K) :
    squareTerms late 1 (readVec sites g z) (earlyFactor g (g*1))
      (affine (readVec wZero g z) (readVec wSlope g z) t)
      (affine (readVec hZero g z) (readVec hSlope g z) t) 1=
      powerRead (fun i=>val (quint1 i) g z) t := by
  have shift : ((1:ℤ):K)=(1:K):=by norm_num
  have opening : (fun i=>val (openForm law 1 i) g z)=earlyFactor g (g*1):=by
    funext i
    change val _ _ _=Graded.DelayedRatio.Factor g (g*1) i.val
    simpa only [shift] using openForm_val law 1 i g z p.quadratic
  have coefficient : (fun i=>val (mult1 i) g z)=multiplier 1 (readVec sites g z) (earlyFactor g (g*1)) 1:=by
    funext i
    have m:=(reflect_eq _ _ _ g z p.base (mult_1 i)).symm.trans (multForm_val law 1 1 sites 1 i g z p.quadratic)
    rw [opening] at m
    exact m
  have sample (j : Fin 7) : val (sampleSum law mult1 wZero wSlope hZero hSlope (j.val:ℤ)) g z=
      val (vectorSample quint1 (j.val:ℤ)) g z:=by
    fin_cases j
    · exact reflect_eq _ _ _ g z p.base square_1_0
    · exact reflect_eq _ _ _ g z p.base square_1_1
    · exact reflect_eq _ _ _ g z p.base square_1_2
    · exact reflect_eq _ _ _ g z p.base square_1_3
    · exact reflect_eq _ _ _ g z p.base square_1_4
    · exact reflect_eq _ _ _ g z p.base square_1_5
    · exact reflect_eq _ _ _ g z p.base square_1_6
  apply seven_original_squares
  intro j
  simpa only [Int.cast_natCast] using original_sample p.quadratic 1 (readVec sites g z)
    (earlyFactor g (g*1)) mult1 wZero wSlope hZero hSlope quint1 1 (j.val:ℤ) coefficient (sample j)

end RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame1D12
