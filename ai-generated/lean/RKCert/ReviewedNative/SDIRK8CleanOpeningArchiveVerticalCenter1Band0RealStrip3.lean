module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1StripFit

@[expose] public section

/-! Only the real q0 diagonal strip 24 through 31.
The original atom lists are sliced in place; no accepted low strip
is reevaluated, and no whole band or imaginary value is computed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open RegularClock
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def centerOneBand0RealStrip3Expr : Expr :=
  centerOneBand Zsqrtd.re 0 (mapDiagonalLists (List.take 8) (mapDiagonalLists (List.drop 8) (mapDiagonalLists (List.drop 8) (mapDiagonalLists (List.drop 8) [SymmetricSource.q0]))))

def centerOneBand0RealStrip3Data : ℤ×ℕ := (16862426082735679029223382209852610858261371705235800912360802336955439002035680237405666944311098877485856891994905024706928223966518582441984934658229621603999998228363890285708414118268250514822227316437406472637897924373680662544279306598741300383205647518681500587231509206661174797886928015699513527700330690065997229142983482534384052575623214203433792675627676742580738037544979226798221562145776027931700342935195818348601332360806400,13164036458569648337239753460458804039861886925068638906788872192)

private theorem strip_value :
    Packing.read (26959946667150639794667015087019630673637144422540572481103610249216:ℤ) centerOneBand0RealStrip3Expr=centerOneBand0RealStrip3Data.1 := by
  rw [centerOneBand0RealStrip3Expr,centerOneBand,pow_zero,mul_one]
  decide

private theorem strip_bound :
    bound centerOneBand0RealStrip3Expr≤centerOneBand0RealStrip3Data.2 := by
  rw [centerOneBand0RealStrip3Expr,centerOneBand,pow_zero,mul_one]
  decide

theorem center_one_band0_real_strip3_fit :
    Packing.read (26959946667150639794667015087019630673637144422540572481103610249216:ℤ) centerOneBand0RealStrip3Expr=centerOneBand0RealStrip3Data.1 ∧
      bound centerOneBand0RealStrip3Expr≤centerOneBand0RealStrip3Data.2 :=
  ⟨strip_value,strip_bound⟩

theorem center_one_band0_real_strip3_prepend {vs : List (ℤ×ℕ)}
    (tail : DiagonalStripsFit 26959946667150639794667015087019630673637144422540572481103610249216 Zsqrtd.re 0 8 vs
      (mapDiagonalLists (List.drop 8) (mapDiagonalLists (List.drop 8) (mapDiagonalLists (List.drop 8) (mapDiagonalLists (List.drop 8) [SymmetricSource.q0]))))) :
    DiagonalStripsFit 26959946667150639794667015087019630673637144422540572481103610249216 Zsqrtd.re 0 8 (centerOneBand0RealStrip3Data::vs)
      (mapDiagonalLists (List.drop 8) (mapDiagonalLists (List.drop 8) (mapDiagonalLists (List.drop 8) [SymmetricSource.q0]))) :=
  ⟨strip_value,strip_bound,tail⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
