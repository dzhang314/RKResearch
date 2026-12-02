module

public import RKCert.ReviewedNative.SDIRK9GradedRoleMembership
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid14Part00
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid14Part01
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid14Part02
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid14Part03
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid14Part04
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid14Part05

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def listedMid14 : List Role := literalMid14Part00 ++ literalMid14Part01 ++ literalMid14Part02 ++ literalMid14Part03 ++ literalMid14Part04 ++ literalMid14Part05
private theorem paidMid14 : listedMid14.all casePaid=true := by
  simp only [listedMid14,List.all_append,Bool.true_and,checkedMid14Part00,checkedMid14Part01,checkedMid14Part02,checkedMid14Part03,checkedMid14Part04,checkedMid14Part05]

theorem structuralMid14 : MidAt (fun g => casePaid g=true) 1 4 := by
  apply mid_members 1 4 listedMid14 paidMid14
  unfold MidAt PaidMember
  decide +kernel

end RKResearch.Certified.SDIRK9Graded
