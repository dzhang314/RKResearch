module

public import RKCert.ReviewedNative.SDIRK9GradedRoleMembership
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid33Part00
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid33Part01
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid33Part02
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid33Part03
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid33Part04
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid33Part05
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid33Part06

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def listedMid33 : List Role := literalMid33Part00 ++ literalMid33Part01 ++ literalMid33Part02 ++ literalMid33Part03 ++ literalMid33Part04 ++ literalMid33Part05 ++ literalMid33Part06
private theorem paidMid33 : listedMid33.all casePaid=true := by
  simp only [listedMid33,List.all_append,Bool.true_and,checkedMid33Part00,checkedMid33Part01,checkedMid33Part02,checkedMid33Part03,checkedMid33Part04,checkedMid33Part05,checkedMid33Part06]

theorem structuralMid33 : MidAt (fun g => casePaid g=true) 3 3 := by
  apply mid_members 3 3 listedMid33 paidMid33
  unfold MidAt PaidMember
  decide +kernel

end RKResearch.Certified.SDIRK9Graded
