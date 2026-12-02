module

public import RKCert.ReviewedNative.SDIRK9GradedRoleMembership
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid34Part00
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid34Part01
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid34Part02
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid34Part03
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid34Part04
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid34Part05
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid34Part06
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid34Part07
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid34Part08

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def listedMid34 : List Role := literalMid34Part00 ++ literalMid34Part01 ++ literalMid34Part02 ++ literalMid34Part03 ++ literalMid34Part04 ++ literalMid34Part05 ++ literalMid34Part06 ++ literalMid34Part07 ++ literalMid34Part08
private theorem paidMid34 : listedMid34.all casePaid=true := by
  simp only [listedMid34,List.all_append,Bool.true_and,checkedMid34Part00,checkedMid34Part01,checkedMid34Part02,checkedMid34Part03,checkedMid34Part04,checkedMid34Part05,checkedMid34Part06,checkedMid34Part07,checkedMid34Part08]

theorem structuralMid34 : MidAt (fun g => casePaid g=true) 3 4 := by
  apply mid_members 3 4 listedMid34 paidMid34
  unfold MidAt PaidMember
  decide +kernel

end RKResearch.Certified.SDIRK9Graded
