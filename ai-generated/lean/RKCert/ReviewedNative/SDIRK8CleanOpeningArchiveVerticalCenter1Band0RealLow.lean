module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1DiagonalSplit

@[expose] public section

/-! Only the real q0 diagonal strip at indices 0 through 7. The
canonical atoms are sliced in place. No other band, high strip,
imaginary read, whole factor, or residue arithmetic is used. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open RegularClock
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def centerOneBand0RealLowExpr : Expr :=
  centerOneBand Zsqrtd.re 0 (mapDiagonalLists (List.take 8) [SymmetricSource.q0])

def centerOneBand0RealLowData : ℤ×ℕ := (-5807174441130424647257219459116028194699976606693886293298171730809996175226859630203766308558787070338876653609111273702770018810957446643501818817546140416255849033119970482537238393025056694688678538568208778524671468577577849415119235882103970707014931661488786100510822627460704827843508087860172972542398029267269405520317953912223203941143615963197545599283926243185606219382738557836223416045792672218948918623043350858025397955234022164513572113258529936480584965473430231953065835539968,13164036458569648337239753460458804039861886925068638906788872192)

private theorem band0_real_low_value :
    Packing.read (26959946667150639794667015087019630673637144422540572481103610249216:ℤ) centerOneBand0RealLowExpr=centerOneBand0RealLowData.1 := by
  rw [centerOneBand0RealLowExpr,centerOneBand,pow_zero,mul_one]
  decide

private theorem band0_real_low_bound :
    bound centerOneBand0RealLowExpr≤centerOneBand0RealLowData.2 := by
  rw [centerOneBand0RealLowExpr,centerOneBand,pow_zero,mul_one]
  decide

theorem center_one_band0_real_low_fit :
    Packing.read (26959946667150639794667015087019630673637144422540572481103610249216:ℤ) centerOneBand0RealLowExpr=centerOneBand0RealLowData.1 ∧
      bound centerOneBand0RealLowExpr≤centerOneBand0RealLowData.2 :=
  ⟨band0_real_low_value,band0_real_low_bound⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
