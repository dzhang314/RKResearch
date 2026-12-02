module

public import RKCert.ReviewedNative.SDIRK9GradedRoleMembership
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid44Part00
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid44Part01
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid44Part02
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid44Part03
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid44Part04
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid44Part05
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid44Part06
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid44Part07
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid44Part08
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid44Part09
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid44Part10
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid44Part11

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def listedMid44 : List Role := literalMid44Part00 ++ literalMid44Part01 ++ literalMid44Part02 ++ literalMid44Part03 ++ literalMid44Part04 ++ literalMid44Part05 ++ literalMid44Part06 ++ literalMid44Part07 ++ literalMid44Part08 ++ literalMid44Part09 ++ literalMid44Part10 ++ literalMid44Part11
private theorem paidMid44 : listedMid44.all casePaid=true := by
  simp only [listedMid44,List.all_append,Bool.true_and,checkedMid44Part00,checkedMid44Part01,checkedMid44Part02,checkedMid44Part03,checkedMid44Part04,checkedMid44Part05,checkedMid44Part06,checkedMid44Part07,checkedMid44Part08,checkedMid44Part09,checkedMid44Part10,checkedMid44Part11]

theorem structuralMid44 : MidAt (fun g => casePaid g=true) 4 4 := by
  apply mid_members 4 4 listedMid44 paidMid44
  unfold MidAt PaidMember
  decide +kernel

end RKResearch.Certified.SDIRK9Graded
