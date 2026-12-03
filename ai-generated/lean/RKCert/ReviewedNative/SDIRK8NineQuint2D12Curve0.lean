module

public import RKCert.ReviewedNative.SDIRK8NineQuint2D12Multiplier0
public import RKCert.ReviewedNative.SDIRK8NineQuint2D12Sample00
public import RKCert.ReviewedNative.SDIRK8NineQuint2D12Sample01
public import RKCert.ReviewedNative.SDIRK8NineQuint2D12Sample02
public import RKCert.ReviewedNative.SDIRK8NineQuint2D12Sample03
public import RKCert.ReviewedNative.SDIRK8NineQuint2D12Sample04
public import RKCert.ReviewedNative.SDIRK8NineQuint2D12Sample05
public import RKCert.ReviewedNative.SDIRK8NineQuint2D12Sample06
public import RKCert.ReviewedNative.SDIRK8NineOriginalSampleTransfer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame2D12
open ThreeClocks DepthEight.LostHead DepthEight.ShortFace OrientedPencil IntegerPolyRootReplay QuadraticPackedRead

open OriginalMarkFit MarkedQuadrature MarkedQuadrature.NineFit SixAffineProducts
variable {K : Type*} [Field K] [CharZero K] {g y z : K}

theorem curve_0 (p : Section pencilTwelve2 law yr g y z) (t : K) :
    squareTerms late 0 (readVec sites g z) (earlyFactor g (g*2))
      (affine (readVec wZero g z) (readVec wSlope g z) t)
      (affine (readVec hZero g z) (readVec hSlope g z) t) 0=
      powerRead (fun i=>val (quint0 i) g z) t := by
  have shift : ((2:ℤ):K)=(2:K):=by norm_num
  have opening : (fun i=>val (openForm law 2 i) g z)=earlyFactor g (g*2):=by
    funext i
    change val _ _ _=Graded.DelayedRatio.Factor g (g*2) i.val
    simpa only [shift] using openForm_val law 2 i g z p.quadratic
  have coefficient : (fun i=>val (mult0 i) g z)=multiplier 0 (readVec sites g z) (earlyFactor g (g*2)) 0:=by
    funext i
    have m:=(reflect_eq _ _ _ g z p.base (mult_0 i)).symm.trans (multForm_val law 2 0 sites 0 i g z p.quadratic)
    rw [opening] at m
    exact m
  have sample (j : Fin 7) : val (sampleSum law mult0 wZero wSlope hZero hSlope (j.val:ℤ)) g z=
      val (vectorSample quint0 (j.val:ℤ)) g z:=by
    fin_cases j
    · exact reflect_eq _ _ _ g z p.base square_0_0
    · exact reflect_eq _ _ _ g z p.base square_0_1
    · exact reflect_eq _ _ _ g z p.base square_0_2
    · exact reflect_eq _ _ _ g z p.base square_0_3
    · exact reflect_eq _ _ _ g z p.base square_0_4
    · exact reflect_eq _ _ _ g z p.base square_0_5
    · exact reflect_eq _ _ _ g z p.base square_0_6
  apply seven_original_squares
  intro j
  simpa only [Int.cast_natCast] using original_sample p.quadratic 0 (readVec sites g z)
    (earlyFactor g (g*2)) mult0 wZero wSlope hZero hSlope quint0 0 (j.val:ℤ) coefficient (sample j)

end RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame2D12
