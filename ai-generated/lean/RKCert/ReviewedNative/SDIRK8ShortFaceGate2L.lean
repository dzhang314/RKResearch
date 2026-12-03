module

public import RKCert.ReviewedNative.SDIRK8ShortFaceFits2L
public import RKCert.ReviewedNative.SDIRK8ShortFacePts2L0
public import RKCert.ReviewedNative.SDIRK8ShortFacePts2L1
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open LostHead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open MarkedProjection
variable {K : Type*} [Field K] [CharZero K]

theorem form2L (g v : K) : form (input p2L g v)=hor10 v (values g h2) := by
  apply fit_form _ _ g _ v
  intro i
  fin_cases i
  · exact eq_of_packed g check2LPt0
  · exact eq_of_packed g check2LPt1
  · exact eq_of_packed g check2LPt2
  · exact eq_of_packed g check2LPt3
  · exact eq_of_packed g check2LPt4
  · exact eq_of_packed g check2LPt5
  · exact eq_of_packed g check2LPt6
  · exact eq_of_packed g check2LPt7
  · exact eq_of_packed g check2LPt8
  · exact eq_of_packed g check2LPt9

theorem pay2L (g v : K) (ng : g≠0) (q : localFlag true g (g*v) (g*2)=0) : hor10 v (values g h2)=0 :=
  (form2L g v).symm.trans (lift_gate _ ng p2L (fit2L g v) q)

end RKResearch.Certified.Graded.DepthEight.ShortFace
