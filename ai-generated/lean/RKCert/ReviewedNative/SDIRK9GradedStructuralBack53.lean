module

public import RKCert.ReviewedNative.SDIRK9GradedRoleMembership
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack53Part00
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack53Part01
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack53Part02
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack53Part03
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack53Part04
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack53Part05
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack53Part06
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack53Part07
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack53Part08
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack53Part09
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack53Part10
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack53Part11
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack53Part12
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack53Part13

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def listedBack53 : List Role := literalBack53Part00 ++ literalBack53Part01 ++ literalBack53Part02 ++ literalBack53Part03 ++ literalBack53Part04 ++ literalBack53Part05 ++ literalBack53Part06 ++ literalBack53Part07 ++ literalBack53Part08 ++ literalBack53Part09 ++ literalBack53Part10 ++ literalBack53Part11 ++ literalBack53Part12 ++ literalBack53Part13
private theorem paidBack53 : listedBack53.all casePaid=true := by
  simp only [listedBack53,List.all_append,Bool.true_and,checkedBack53Part00,checkedBack53Part01,checkedBack53Part02,checkedBack53Part03,checkedBack53Part04,checkedBack53Part05,checkedBack53Part06,checkedBack53Part07,checkedBack53Part08,checkedBack53Part09,checkedBack53Part10,checkedBack53Part11,checkedBack53Part12,checkedBack53Part13]

theorem structuralBack53 : BackAt (fun g => casePaid g=true) 5 3 := by
  apply back_members 5 3 listedBack53 paidBack53
  unfold BackAt PaidMember
  decide +kernel

end RKResearch.Certified.SDIRK9Graded
