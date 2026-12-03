module

public import RKCert.ReviewedNative.SDIRK8LostRRow0
public import RKCert.ReviewedNative.SDIRK8LostRRow1
public import RKCert.ReviewedNative.SDIRK8LostRRow2
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [CommRing K]

theorem resultR_zero (g x : K) (l : hor4 x (values g L)=0) (p : hor10 x (values g R)=0) :
    eval resR g=0 := by
  have z:=collect_rows x (values g L) (values g uR) (values g R) (values g vR) (eval resR g)
    (rRow0 g) (rRow1 g) (rRow2 g) (rRow3 g) (rRow4 g) (rRow5 g) (rRow6 g) (rRow7 g) (rRow8 g) (rRow9 g) (rRowA g) (rRowB g)
  simpa [l,p] using z.symm

end RKResearch.Certified.Graded.DepthEight.LostHead
