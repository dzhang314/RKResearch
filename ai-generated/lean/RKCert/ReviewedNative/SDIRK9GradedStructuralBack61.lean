module

public import RKCert.ReviewedNative.SDIRK9GradedRoleMembership
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack61Part00
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack61Part01
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack61Part02
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack61Part03
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack61Part04
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack61Part05
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack61Part06
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack61Part07
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack61Part08
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack61Part09
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack61Part10
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack61Part11
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack61Part12
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack61Part13

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def listedBack61 : List Role := literalBack61Part00 ++ literalBack61Part01 ++ literalBack61Part02 ++ literalBack61Part03 ++ literalBack61Part04 ++ literalBack61Part05 ++ literalBack61Part06 ++ literalBack61Part07 ++ literalBack61Part08 ++ literalBack61Part09 ++ literalBack61Part10 ++ literalBack61Part11 ++ literalBack61Part12 ++ literalBack61Part13
private theorem paidBack61 : listedBack61.all casePaid=true := by
  simp only [listedBack61,List.all_append,Bool.true_and,checkedBack61Part00,checkedBack61Part01,checkedBack61Part02,checkedBack61Part03,checkedBack61Part04,checkedBack61Part05,checkedBack61Part06,checkedBack61Part07,checkedBack61Part08,checkedBack61Part09,checkedBack61Part10,checkedBack61Part11,checkedBack61Part12,checkedBack61Part13]

theorem structuralBack61 : BackAt (fun g => casePaid g=true) 6 1 := by
  apply back_members 6 1 listedBack61 paidBack61
  unfold BackAt PaidMember
  decide +kernel

end RKResearch.Certified.SDIRK9Graded
