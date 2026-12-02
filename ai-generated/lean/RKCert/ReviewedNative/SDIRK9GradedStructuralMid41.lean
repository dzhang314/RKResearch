module

public import RKCert.ReviewedNative.SDIRK9GradedRoleMembership
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid41Part00
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid41Part01
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid41Part02
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid41Part03
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid41Part04
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid41Part05

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def listedMid41 : List Role := literalMid41Part00 ++ literalMid41Part01 ++ literalMid41Part02 ++ literalMid41Part03 ++ literalMid41Part04 ++ literalMid41Part05
private theorem paidMid41 : listedMid41.all casePaid=true := by
  simp only [listedMid41,List.all_append,Bool.true_and,checkedMid41Part00,checkedMid41Part01,checkedMid41Part02,checkedMid41Part03,checkedMid41Part04,checkedMid41Part05]

theorem structuralMid41 : MidAt (fun g => casePaid g=true) 4 1 := by
  apply mid_members 4 1 listedMid41 paidMid41
  unfold MidAt PaidMember
  decide +kernel

end RKResearch.Certified.SDIRK9Graded
