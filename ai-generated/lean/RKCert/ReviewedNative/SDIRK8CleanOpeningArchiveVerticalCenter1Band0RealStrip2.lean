module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1StripFit

@[expose] public section

/-! Only the real q0 diagonal strip 16 through 23.
The original atom lists are sliced in place; no accepted low strip
is reevaluated, and no whole band or imaginary value is computed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open RegularClock
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def centerOneBand0RealStrip2Expr : Expr :=
  centerOneBand Zsqrtd.re 0 (mapDiagonalLists (List.take 8) (mapDiagonalLists (List.drop 8) (mapDiagonalLists (List.drop 8) [SymmetricSource.q0])))

def centerOneBand0RealStrip2Data : ℤ×ℕ := (-2764830659701423040362933180534874370440073410150764875185468311212542572969253237491695906705465973788949543064379729525414433616184749581964965963383021860502142328422368996552804077003707495201674197419084856937791910765533573579432671420503451952349579657644727609358775757727337052769435475652584320885567574349704814303820520628622548016749340899146956656802316406954798907943820956517118070686654355287273943211661166359808060138852432542957307619056787860939800911995371082430794492315410943640160174080,13164036458569648337239753460458804039861886925068638906788872192)

private theorem strip_value :
    Packing.read (26959946667150639794667015087019630673637144422540572481103610249216:ℤ) centerOneBand0RealStrip2Expr=centerOneBand0RealStrip2Data.1 := by
  rw [centerOneBand0RealStrip2Expr,centerOneBand,pow_zero,mul_one]
  decide

private theorem strip_bound :
    bound centerOneBand0RealStrip2Expr≤centerOneBand0RealStrip2Data.2 := by
  rw [centerOneBand0RealStrip2Expr,centerOneBand,pow_zero,mul_one]
  decide

theorem center_one_band0_real_strip2_fit :
    Packing.read (26959946667150639794667015087019630673637144422540572481103610249216:ℤ) centerOneBand0RealStrip2Expr=centerOneBand0RealStrip2Data.1 ∧
      bound centerOneBand0RealStrip2Expr≤centerOneBand0RealStrip2Data.2 :=
  ⟨strip_value,strip_bound⟩

theorem center_one_band0_real_strip2_prepend {vs : List (ℤ×ℕ)}
    (tail : DiagonalStripsFit 26959946667150639794667015087019630673637144422540572481103610249216 Zsqrtd.re 0 8 vs
      (mapDiagonalLists (List.drop 8) (mapDiagonalLists (List.drop 8) (mapDiagonalLists (List.drop 8) [SymmetricSource.q0])))) :
    DiagonalStripsFit 26959946667150639794667015087019630673637144422540572481103610249216 Zsqrtd.re 0 8 (centerOneBand0RealStrip2Data::vs)
      (mapDiagonalLists (List.drop 8) (mapDiagonalLists (List.drop 8) [SymmetricSource.q0])) :=
  ⟨strip_value,strip_bound,tail⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
