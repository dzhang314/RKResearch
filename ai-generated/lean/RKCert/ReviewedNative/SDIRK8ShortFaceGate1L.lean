module

public import RKCert.ReviewedNative.SDIRK8ShortFaceFits1L
public import RKCert.ReviewedNative.SDIRK8ShortFacePts1L0
public import RKCert.ReviewedNative.SDIRK8ShortFacePts1L1
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open LostHead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open MarkedProjection
variable {K : Type*} [Field K] [CharZero K]

theorem form1L (g v : K) : form (input p1L g v)=hor10 v (values g h1) := by
  apply fit_form _ _ g _ v
  intro i
  fin_cases i
  · exact eq_of_packed g check1LPt0
  · exact eq_of_packed g check1LPt1
  · exact eq_of_packed g check1LPt2
  · exact eq_of_packed g check1LPt3
  · exact eq_of_packed g check1LPt4
  · exact eq_of_packed g check1LPt5
  · exact eq_of_packed g check1LPt6
  · exact eq_of_packed g check1LPt7
  · exact eq_of_packed g check1LPt8
  · exact eq_of_packed g check1LPt9

theorem pay1L (g v : K) (ng : g≠0) (q : localFlag true g (g*v) (g*1)=0) : hor10 v (values g h1)=0 :=
  (form1L g v).symm.trans (lift_gate _ ng p1L (fit1L g v) q)

end RKResearch.Certified.Graded.DepthEight.ShortFace
