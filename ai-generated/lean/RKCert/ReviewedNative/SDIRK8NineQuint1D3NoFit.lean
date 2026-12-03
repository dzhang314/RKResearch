module

public import RKCert.ReviewedNative.SDIRK8NineQuint1D3Curve0
public import RKCert.ReviewedNative.SDIRK8NineQuint1D3Curve1
public import RKCert.ReviewedNative.SDIRK8NineQuint1D3Bezout
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame1D3
open ThreeClocks DepthEight.LostHead DepthEight.ShortFace OrientedPencil IntegerPolyRootReplay QuadraticPackedRead

open OriginalMarkFit MarkedQuadrature MarkedQuadrature.NineFit SixAffineProducts
variable {K : Type*} [Field K] [CharZero K] {g y z : K}

theorem fitted_false {c w h : Fin 9→K} {g y : K}
    (fit : FittedFiber pencilThree1 law yr sites wZero wSlope hZero hSlope 1 c (earlyFactor g (g*1)) w h g y) : False := by
  obtain ⟨z,p,coord,paid⟩:=fit
  subst c
  let t:=moment w (readVec sites g z) 8-(1:K)/9
  apply quintics_coprime _ _ _ _ (bezout_samples p) t
  · exact (curve_0 p t).symm.trans (paid.centered 0 (by decide))
  · exact (curve_1 p t).symm.trans (paid.centered 1 (by decide))

end RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame1D3
