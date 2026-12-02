module

public import RKCert.ReviewedNative.SDIRK9GradedRoleMembership
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack54Part00
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack54Part01
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack54Part02
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack54Part03
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack54Part04
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack54Part05
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack54Part06
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack54Part07
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack54Part08
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack54Part09
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack54Part10

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def listedBack54 : List Role := literalBack54Part00 ++ literalBack54Part01 ++ literalBack54Part02 ++ literalBack54Part03 ++ literalBack54Part04 ++ literalBack54Part05 ++ literalBack54Part06 ++ literalBack54Part07 ++ literalBack54Part08 ++ literalBack54Part09 ++ literalBack54Part10
private theorem paidBack54 : listedBack54.all casePaid=true := by
  simp only [listedBack54,List.all_append,Bool.true_and,checkedBack54Part00,checkedBack54Part01,checkedBack54Part02,checkedBack54Part03,checkedBack54Part04,checkedBack54Part05,checkedBack54Part06,checkedBack54Part07,checkedBack54Part08,checkedBack54Part09,checkedBack54Part10]

theorem structuralBack54 : BackAt (fun g => casePaid g=true) 5 4 := by
  apply back_members 5 4 listedBack54 paidBack54
  unfold BackAt PaidMember
  decide +kernel

end RKResearch.Certified.SDIRK9Graded
