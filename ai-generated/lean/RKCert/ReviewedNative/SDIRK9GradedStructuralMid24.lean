module

public import RKCert.ReviewedNative.SDIRK9GradedRoleMembership
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid24Part00
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid24Part01
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid24Part02
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid24Part03
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid24Part04

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def listedMid24 : List Role := literalMid24Part00 ++ literalMid24Part01 ++ literalMid24Part02 ++ literalMid24Part03 ++ literalMid24Part04
private theorem paidMid24 : listedMid24.all casePaid=true := by
  simp only [listedMid24,List.all_append,Bool.true_and,checkedMid24Part00,checkedMid24Part01,checkedMid24Part02,checkedMid24Part03,checkedMid24Part04]

theorem structuralMid24 : MidAt (fun g => casePaid g=true) 2 4 := by
  apply mid_members 2 4 listedMid24 paidMid24
  unfold MidAt PaidMember
  decide +kernel

end RKResearch.Certified.SDIRK9Graded
