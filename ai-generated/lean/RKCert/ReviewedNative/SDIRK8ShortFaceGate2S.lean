module

public import RKCert.ReviewedNative.SDIRK8ShortFaceFits2S
public import RKCert.ReviewedNative.SDIRK8ShortFacePts2S0
public import RKCert.ReviewedNative.SDIRK8ShortFacePts2S1
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open LostHead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open MarkedProjection
variable {K : Type*} [Field K] [CharZero K]

theorem form2S (g v : K) : form (input p2S g v)=hor10 v (values g f2) := by
  apply fit_form _ _ g _ v
  intro i
  fin_cases i
  · exact eq_of_packed g check2SPt0
  · exact eq_of_packed g check2SPt1
  · exact eq_of_packed g check2SPt2
  · exact eq_of_packed g check2SPt3
  · exact eq_of_packed g check2SPt4
  · exact eq_of_packed g check2SPt5
  · exact eq_of_packed g check2SPt6
  · exact eq_of_packed g check2SPt7
  · exact eq_of_packed g check2SPt8
  · exact eq_of_packed g check2SPt9

theorem pay2S (g v : K) (ng : g≠0) (q : localFlag false g (g*2) (g*v)=0) : hor10 v (values g f2)=0 :=
  (form2S g v).symm.trans (lift_gate _ ng p2S (fit2S g v) q)

end RKResearch.Certified.Graded.DepthEight.ShortFace
