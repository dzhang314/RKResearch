module

public import RKCert.ReviewedNative.SDIRK9GradedRoleMembership
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack52Part00
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack52Part01
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack52Part02
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack52Part03
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack52Part04
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack52Part05
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack52Part06
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack52Part07
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack52Part08
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack52Part09
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack52Part10
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack52Part11
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack52Part12
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack52Part13

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def listedBack52 : List Role := literalBack52Part00 ++ literalBack52Part01 ++ literalBack52Part02 ++ literalBack52Part03 ++ literalBack52Part04 ++ literalBack52Part05 ++ literalBack52Part06 ++ literalBack52Part07 ++ literalBack52Part08 ++ literalBack52Part09 ++ literalBack52Part10 ++ literalBack52Part11 ++ literalBack52Part12 ++ literalBack52Part13
private theorem paidBack52 : listedBack52.all casePaid=true := by
  simp only [listedBack52,List.all_append,Bool.true_and,checkedBack52Part00,checkedBack52Part01,checkedBack52Part02,checkedBack52Part03,checkedBack52Part04,checkedBack52Part05,checkedBack52Part06,checkedBack52Part07,checkedBack52Part08,checkedBack52Part09,checkedBack52Part10,checkedBack52Part11,checkedBack52Part12,checkedBack52Part13]

theorem structuralBack52 : BackAt (fun g => casePaid g=true) 5 2 := by
  apply back_members 5 2 listedBack52 paidBack52
  unfold BackAt PaidMember
  decide +kernel

end RKResearch.Certified.SDIRK9Graded
