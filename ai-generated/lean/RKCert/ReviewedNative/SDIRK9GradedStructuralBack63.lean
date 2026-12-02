module

public import RKCert.ReviewedNative.SDIRK9GradedRoleMembership
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack63Part00
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack63Part01
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack63Part02
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack63Part03
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack63Part04
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack63Part05
public import RKCert.ReviewedNative.SDIRK9GradedLiteralBack63Part06

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def listedBack63 : List Role := literalBack63Part00 ++ literalBack63Part01 ++ literalBack63Part02 ++ literalBack63Part03 ++ literalBack63Part04 ++ literalBack63Part05 ++ literalBack63Part06
private theorem paidBack63 : listedBack63.all casePaid=true := by
  simp only [listedBack63,List.all_append,Bool.true_and,checkedBack63Part00,checkedBack63Part01,checkedBack63Part02,checkedBack63Part03,checkedBack63Part04,checkedBack63Part05,checkedBack63Part06]

theorem structuralBack63 : BackAt (fun g => casePaid g=true) 6 3 := by
  apply back_members 6 3 listedBack63 paidBack63
  unfold BackAt PaidMember
  decide +kernel

end RKResearch.Certified.SDIRK9Graded
