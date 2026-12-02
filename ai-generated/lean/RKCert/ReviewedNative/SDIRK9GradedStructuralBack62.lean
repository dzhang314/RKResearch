module

public import RKCert.ReviewedNative.SDIRK9GradedRoleMembership
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack62Part00
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack62Part01
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack62Part02
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack62Part03
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack62Part04
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack62Part05
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack62Part06

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def listedBack62 : List Role := literalBack62Part00 ++ literalBack62Part01 ++ literalBack62Part02 ++ literalBack62Part03 ++ literalBack62Part04 ++ literalBack62Part05 ++ literalBack62Part06
private theorem paidBack62 : listedBack62.all casePaid=true := by
  simp only [listedBack62,List.all_append,Bool.true_and,checkedBack62Part00,checkedBack62Part01,checkedBack62Part02,checkedBack62Part03,checkedBack62Part04,checkedBack62Part05,checkedBack62Part06]

theorem structuralBack62 : BackAt (fun g => casePaid g=true) 6 2 := by
  apply back_members 6 2 listedBack62 paidBack62
  unfold BackAt PaidMember
  decide +kernel

end RKResearch.Certified.SDIRK9Graded
