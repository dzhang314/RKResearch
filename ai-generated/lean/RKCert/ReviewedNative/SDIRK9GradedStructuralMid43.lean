module

public import RKCert.ReviewedNative.SDIRK9GradedRoleMembership
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid43Part00
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid43Part01
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid43Part02
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid43Part03
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid43Part04
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid43Part05
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid43Part06
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid43Part07
public import RKCert.ReviewedNative.SDIRK9GradedLiteralMid43Part08

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def listedMid43 : List Role := literalMid43Part00 ++ literalMid43Part01 ++ literalMid43Part02 ++ literalMid43Part03 ++ literalMid43Part04 ++ literalMid43Part05 ++ literalMid43Part06 ++ literalMid43Part07 ++ literalMid43Part08
private theorem paidMid43 : listedMid43.all casePaid=true := by
  simp only [listedMid43,List.all_append,Bool.true_and,checkedMid43Part00,checkedMid43Part01,checkedMid43Part02,checkedMid43Part03,checkedMid43Part04,checkedMid43Part05,checkedMid43Part06,checkedMid43Part07,checkedMid43Part08]

theorem structuralMid43 : MidAt (fun g => casePaid g=true) 4 3 := by
  apply mid_members 4 3 listedMid43 paidMid43
  unfold MidAt PaidMember
  decide +kernel

end RKResearch.Certified.SDIRK9Graded
