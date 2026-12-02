module

public import RKCert.ReviewedNative.SDIRK9GradedRoleMembership
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack51Part00
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack51Part01
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack51Part02
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack51Part03
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack51Part04
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack51Part05
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack51Part06
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack51Part07
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack51Part08
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack51Part09
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack51Part10
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack51Part11
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack51Part12
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack51Part13
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack51Part14
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack51Part15
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack51Part16
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack51Part17
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack51Part18
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack51Part19
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack51Part20

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def listedBack51 : List Role := literalBack51Part00 ++ literalBack51Part01 ++ literalBack51Part02 ++ literalBack51Part03 ++ literalBack51Part04 ++ literalBack51Part05 ++ literalBack51Part06 ++ literalBack51Part07 ++ literalBack51Part08 ++ literalBack51Part09 ++ literalBack51Part10 ++ literalBack51Part11 ++ literalBack51Part12 ++ literalBack51Part13 ++ literalBack51Part14 ++ literalBack51Part15 ++ literalBack51Part16 ++ literalBack51Part17 ++ literalBack51Part18 ++ literalBack51Part19 ++ literalBack51Part20
private theorem paidBack51 : listedBack51.all casePaid=true := by
  simp only [listedBack51,List.all_append,Bool.true_and,checkedBack51Part00,checkedBack51Part01,checkedBack51Part02,checkedBack51Part03,checkedBack51Part04,checkedBack51Part05,checkedBack51Part06,checkedBack51Part07,checkedBack51Part08,checkedBack51Part09,checkedBack51Part10,checkedBack51Part11,checkedBack51Part12,checkedBack51Part13,checkedBack51Part14,checkedBack51Part15,checkedBack51Part16,checkedBack51Part17,checkedBack51Part18,checkedBack51Part19,checkedBack51Part20]

theorem structuralBack51 : BackAt (fun g => casePaid g=true) 5 1 := by
  apply back_members 5 1 listedBack51 paidBack51
  unfold BackAt PaidMember
  decide +kernel

end RKResearch.Certified.SDIRK9Graded
