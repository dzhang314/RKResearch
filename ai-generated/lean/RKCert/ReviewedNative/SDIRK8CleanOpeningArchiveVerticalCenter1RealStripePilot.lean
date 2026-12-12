module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1AllBandFits
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1RightStripTapes
import RKCert.ReviewedNative.IntegerPackedQuotientDecode

@[expose] public section

/-! On the real plane, reuse the fifteen existing strip tables and
one existing packed q18 numeral. Check the six-digit q18 read and
only the lowest stripe of the exact tensor/factor comparison. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def centerOneBand18RealTape : ZP :=
  signedDigits (centerOnePackedRadix^8) 6 centerOneBand18RealData.1

theorem center_one_q18_real_tape_read :
    eval centerOneBand18RealTape ((centerOnePackedRadix:ℤ)^8)=
      centerOneBand18RealData.1 := by
  decide

def centerOneLeftRealStripBlocks : List (List (ℤ×ℕ)) :=
  [centerOneBand0RealStrips,centerOneBand1RealStrips,centerOneBand2RealStrips,
   centerOneBand3RealStrips,centerOneBand4RealStrips,centerOneBand5RealStrips,
   centerOneBand6RealStrips,centerOneBand7RealStrips,centerOneBand8RealStrips,
   centerOneBand9RealStrips,centerOneBand10RealStrips,centerOneBand11RealStrips,
   centerOneBand12RealStrips,centerOneBand13RealStrips,centerOneBand15RealStrips]

def centerOneLeftRealTape : ZP :=
  centerOneStripSum
    (centerOneLeftRealStripBlocks.map (List.map Prod.fst)++[centerOneBand18RealTape])

private theorem center_one_real_values_of_strip_blocks :
    centerOneAllRealValues=
      centerOneLeftRealStripBlocks.map (joinDiagonalStrips (centerOnePackedRadix:ℤ) 8)++
        [centerOneBand18RealData] := rfl

theorem center_one_left_real_tape_read :
    (centerOneAllRealValues.map Prod.fst).sum=
      eval centerOneLeftRealTape ((centerOnePackedRadix:ℤ)^8) := by
  calc
    _=(centerOneLeftRealStripBlocks.map (fun s=>
         (joinDiagonalStrips (centerOnePackedRadix:ℤ) 8 s).1)).sum+
         centerOneBand18RealData.1 := by
      rw [center_one_real_values_of_strip_blocks]
      simp only [List.map_append,List.map_map,Function.comp_def,List.map_cons,
        List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero]
    _=eval (centerOneStripSum (centerOneLeftRealStripBlocks.map (List.map Prod.fst)))
          ((centerOnePackedRadix:ℤ)^8)+
        eval centerOneBand18RealTape ((centerOnePackedRadix:ℤ)^8) := by
      rw [center_one_band_sum_by_strips,center_one_q18_real_tape_read]
    _=_ := by
      simp only [centerOneLeftRealTape,eval_center_one_strip_sum,List.map_append,
        List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

/-- Only diagonal degrees 0 through 7. The RHS unfolds the head of
each of the seven shifted tapes, not any later packed stripe. -/
theorem center_one_real_stripe_zero :
    centerOneLeftRealTape.headD 0=(centerOneRhsRealTape (centerOnePackedRadix:ℤ)).headD 0 := by
  decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
