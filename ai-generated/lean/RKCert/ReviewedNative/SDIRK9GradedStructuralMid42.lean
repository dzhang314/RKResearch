module

public import RKCert.ReviewedNative.SDIRK9GradedRoleMembership
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid42Part00
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid42Part01
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid42Part02
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid42Part03
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid42Part04

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def listedMid42 : List Role := literalMid42Part00 ++ literalMid42Part01 ++ literalMid42Part02 ++ literalMid42Part03 ++ literalMid42Part04
private theorem paidMid42 : listedMid42.all casePaid=true := by
  simp only [listedMid42,List.all_append,Bool.true_and,checkedMid42Part00,checkedMid42Part01,checkedMid42Part02,checkedMid42Part03,checkedMid42Part04]

theorem structuralMid42 : MidAt (fun g => casePaid g=true) 4 2 := by
  apply mid_members 4 2 listedMid42 paidMid42
  unfold MidAt PaidMember
  decide +kernel

end RKResearch.Certified.SDIRK9Graded
