module

public import RKCert.ReviewedNative.SDIRK9GradedRoleMembership
public import RKCert.ReviewedNative.SDIRK9GradedLiteralLow4Part00
public import RKCert.ReviewedNative.SDIRK9GradedLiteralLow4Part01
public import RKCert.ReviewedNative.SDIRK9GradedLiteralLow4Part02
public import RKCert.ReviewedNative.SDIRK9GradedLiteralLow4Part03
public import RKCert.ReviewedNative.SDIRK9GradedLiteralLow4Part04
public import RKCert.ReviewedNative.SDIRK9GradedLiteralLow4Part05
public import RKCert.ReviewedNative.SDIRK9GradedLiteralLow4Part06
public import RKCert.ReviewedNative.SDIRK9GradedLiteralLow4Part07
public import RKCert.ReviewedNative.SDIRK9GradedLiteralLow4Part08

@[expose] public section

namespace RKResearch.Certified.SDIRK9Graded

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def listedLow4 : List Role := literalLow4Part00 ++ literalLow4Part01 ++ literalLow4Part02 ++ literalLow4Part03 ++ literalLow4Part04 ++ literalLow4Part05 ++ literalLow4Part06 ++ literalLow4Part07 ++ literalLow4Part08
private theorem paidLow4 : listedLow4.all casePaid=true := by
  simp only [listedLow4,List.all_append,Bool.true_and,checkedLow4Part00,checkedLow4Part01,checkedLow4Part02,checkedLow4Part03,checkedLow4Part04,checkedLow4Part05,checkedLow4Part06,checkedLow4Part07,checkedLow4Part08]

theorem structuralLow4 : LowAt (fun g => casePaid g=true) 4 := by
  apply low_members 4 listedLow4 paidLow4
  unfold LowAt PaidMember
  decide +kernel

end RKResearch.Certified.SDIRK9Graded
