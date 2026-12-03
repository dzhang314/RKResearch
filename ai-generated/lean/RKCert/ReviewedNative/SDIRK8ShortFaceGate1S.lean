module

public import RKCert.ReviewedNative.SDIRK8ShortFaceFits1S
public import RKCert.ReviewedNative.SDIRK8ShortFacePts1S0
public import RKCert.ReviewedNative.SDIRK8ShortFacePts1S1
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open LostHead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open MarkedProjection
variable {K : Type*} [Field K] [CharZero K]

theorem form1S (g v : K) : form (input p1S g v)=hor10 v (values g f1) := by
  apply fit_form _ _ g _ v
  intro i
  fin_cases i
  · exact eq_of_packed g check1SPt0
  · exact eq_of_packed g check1SPt1
  · exact eq_of_packed g check1SPt2
  · exact eq_of_packed g check1SPt3
  · exact eq_of_packed g check1SPt4
  · exact eq_of_packed g check1SPt5
  · exact eq_of_packed g check1SPt6
  · exact eq_of_packed g check1SPt7
  · exact eq_of_packed g check1SPt8
  · exact eq_of_packed g check1SPt9

theorem pay1S (g v : K) (ng : g≠0) (q : localFlag false g (g*1) (g*v)=0) : hor10 v (values g f1)=0 :=
  (form1S g v).symm.trans (lift_gate _ ng p1S (fit1S g v) q)

end RKResearch.Certified.Graded.DepthEight.ShortFace
