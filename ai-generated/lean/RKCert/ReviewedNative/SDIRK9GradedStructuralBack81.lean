module

public import RKCert.ReviewedNative.SDIRK9GradedRoleMembership
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack81Part00
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack81Part01
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack81Part02
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack81Part03

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def listedBack81 : List Role := literalBack81Part00 ++ literalBack81Part01 ++ literalBack81Part02 ++ literalBack81Part03
private theorem paidBack81 : listedBack81.all casePaid=true := by
  simp only [listedBack81,List.all_append,Bool.true_and,checkedBack81Part00,checkedBack81Part01,checkedBack81Part02,checkedBack81Part03]

theorem structuralBack81 : BackAt (fun g => casePaid g=true) 8 1 := by
  apply back_members 8 1 listedBack81 paidBack81
  unfold BackAt PaidMember
  decide +kernel

end RKResearch.Certified.SDIRK9Graded
