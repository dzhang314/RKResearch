module

public import RKCert.ReviewedNative.SDIRK9GradedRoleMembership
public import RKCert.ReviewedNative.SDIRK9GradedLiteralLow3Part00
public import RKCert.ReviewedNative.SDIRK9GradedLiteralLow3Part01
public import RKCert.ReviewedNative.SDIRK9GradedLiteralLow3Part02
public import RKCert.ReviewedNative.SDIRK9GradedLiteralLow3Part03
public import RKCert.ReviewedNative.SDIRK9GradedLiteralLow3Part04
public import RKCert.ReviewedNative.SDIRK9GradedLiteralLow3Part05

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def listedLow3 : List Role := literalLow3Part00 ++ literalLow3Part01 ++ literalLow3Part02 ++ literalLow3Part03 ++ literalLow3Part04 ++ literalLow3Part05
private theorem paidLow3 : listedLow3.all casePaid=true := by
  simp only [listedLow3,List.all_append,Bool.true_and,checkedLow3Part00,checkedLow3Part01,checkedLow3Part02,checkedLow3Part03,checkedLow3Part04,checkedLow3Part05]

theorem structuralLow3 : LowAt (fun g => casePaid g=true) 3 := by
  apply low_members 3 listedLow3 paidLow3
  unfold LowAt PaidMember
  decide +kernel

end RKResearch.Certified.SDIRK9Graded
