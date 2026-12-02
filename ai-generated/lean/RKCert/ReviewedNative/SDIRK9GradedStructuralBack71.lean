module

public import RKCert.ReviewedNative.SDIRK9GradedRoleMembership
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack71Part00
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack71Part01
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack71Part02
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack71Part03
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack71Part04
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack71Part05
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack71Part06

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def listedBack71 : List Role := literalBack71Part00 ++ literalBack71Part01 ++ literalBack71Part02 ++ literalBack71Part03 ++ literalBack71Part04 ++ literalBack71Part05 ++ literalBack71Part06
private theorem paidBack71 : listedBack71.all casePaid=true := by
  simp only [listedBack71,List.all_append,Bool.true_and,checkedBack71Part00,checkedBack71Part01,checkedBack71Part02,checkedBack71Part03,checkedBack71Part04,checkedBack71Part05,checkedBack71Part06]

theorem structuralBack71 : BackAt (fun g => casePaid g=true) 7 1 := by
  apply back_members 7 1 listedBack71 paidBack71
  unfold BackAt PaidMember
  decide +kernel

end RKResearch.Certified.SDIRK9Graded
