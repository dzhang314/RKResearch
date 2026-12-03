module

public import RKCert.ReviewedNative.SDIRK8NineQuint2D12Curve0
public import RKCert.ReviewedNative.SDIRK8NineQuint2D12Curve1
public import RKCert.ReviewedNative.SDIRK8NineQuint2D12Bezout
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame2D12
open ThreeClocks DepthEight.LostHead DepthEight.ShortFace OrientedPencil IntegerPolyRootReplay QuadraticPackedRead

open OriginalMarkFit MarkedQuadrature MarkedQuadrature.NineFit SixAffineProducts
variable {K : Type*} [Field K] [CharZero K] {g y z : K}

theorem fitted_false {c w h : Fin 9→K} {g y : K}
    (fit : FittedFiber pencilTwelve2 law yr sites wZero wSlope hZero hSlope 0 c (earlyFactor g (g*2)) w h g y) : False := by
  obtain ⟨z,p,coord,paid⟩:=fit
  subst c
  let t:=moment w (readVec sites g z) 8-(1:K)/9
  apply quintics_coprime _ _ _ _ (bezout_samples p) t
  · exact (curve_0 p t).symm.trans (paid.centered 0 (by decide))
  · exact (curve_1 p t).symm.trans (paid.centered 1 (by decide))

end RKResearch.Certified.Graded.DepthNine.ClosedFiber.Frame2D12
