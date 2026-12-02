module

public import RKCert.ReviewedNative.SDIRK9GradedRoleMembership
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack72Part00
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack72Part01
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack72Part02
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack72Part03

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def listedBack72 : List Role := literalBack72Part00 ++ literalBack72Part01 ++ literalBack72Part02 ++ literalBack72Part03
private theorem paidBack72 : listedBack72.all casePaid=true := by
  simp only [listedBack72,List.all_append,Bool.true_and,checkedBack72Part00,checkedBack72Part01,checkedBack72Part02,checkedBack72Part03]

theorem structuralBack72 : BackAt (fun g => casePaid g=true) 7 2 := by
  apply back_members 7 2 listedBack72 paidBack72
  unfold BackAt PaidMember
  decide +kernel

end RKResearch.Certified.SDIRK9Graded
