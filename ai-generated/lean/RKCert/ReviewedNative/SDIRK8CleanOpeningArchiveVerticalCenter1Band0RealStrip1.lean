module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1StripFit

@[expose] public section

/-! Only the real q0 diagonal strip 8 through 15.
The original atom lists are sliced in place; no accepted low strip
is reevaluated, and no whole band or imaginary value is computed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open RegularClock
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def centerOneBand0RealStrip1Expr : Expr :=
  centerOneBand Zsqrtd.re 0 (mapDiagonalLists (List.take 8) (mapDiagonalLists (List.drop 8) [SymmetricSource.q0]))

def centerOneBand0RealStrip1Data : ℤ×ℕ := (-18920437920569471079219260371965166412603821224794179408934089329113445597819512464050955479151540933456662492541418839123462875392333068153411330290910971048489002924557517113318805335683693166878900365276188135987796673333010961269714650293970408534206032759242702892777442775350952500262574201814714222021162495273382508096922801015096333607785481764781408257914151605806386853556640437959034244720366278723974263842167502496829124484107204084275940577099887058718748591461202720721362886042167205167104,13164036458569648337239753460458804039861886925068638906788872192)

private theorem strip_value :
    Packing.read (26959946667150639794667015087019630673637144422540572481103610249216:ℤ) centerOneBand0RealStrip1Expr=centerOneBand0RealStrip1Data.1 := by
  rw [centerOneBand0RealStrip1Expr,centerOneBand,pow_zero,mul_one]
  decide

private theorem strip_bound :
    bound centerOneBand0RealStrip1Expr≤centerOneBand0RealStrip1Data.2 := by
  rw [centerOneBand0RealStrip1Expr,centerOneBand,pow_zero,mul_one]
  decide

theorem center_one_band0_real_strip1_fit :
    Packing.read (26959946667150639794667015087019630673637144422540572481103610249216:ℤ) centerOneBand0RealStrip1Expr=centerOneBand0RealStrip1Data.1 ∧
      bound centerOneBand0RealStrip1Expr≤centerOneBand0RealStrip1Data.2 :=
  ⟨strip_value,strip_bound⟩

theorem center_one_band0_real_strip1_prepend {vs : List (ℤ×ℕ)}
    (tail : DiagonalStripsFit 26959946667150639794667015087019630673637144422540572481103610249216 Zsqrtd.re 0 8 vs
      (mapDiagonalLists (List.drop 8) (mapDiagonalLists (List.drop 8) [SymmetricSource.q0]))) :
    DiagonalStripsFit 26959946667150639794667015087019630673637144422540572481103610249216 Zsqrtd.re 0 8 (centerOneBand0RealStrip1Data::vs)
      (mapDiagonalLists (List.drop 8) [SymmetricSource.q0]) :=
  ⟨strip_value,strip_bound,tail⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
