module

public import RKCert.ReviewedNative.SDIRK8LostSRow0
public import RKCert.ReviewedNative.SDIRK8LostSRow1
public import RKCert.ReviewedNative.SDIRK8LostSRow2
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [CommRing K]

theorem resultS_zero (g x : K) (l : hor4 x (values g L)=0) (p : hor10 x (values g S)=0) :
    eval resS g=0 := by
  have z:=collect_rows x (values g L) (values g uS) (values g S) (values g vS) (eval resS g)
    (sRow0 g) (sRow1 g) (sRow2 g) (sRow3 g) (sRow4 g) (sRow5 g) (sRow6 g) (sRow7 g) (sRow8 g) (sRow9 g) (sRowA g) (sRowB g)
  simpa [l,p] using z.symm

end RKResearch.Certified.Graded.DepthEight.LostHead
