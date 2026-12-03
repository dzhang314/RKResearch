module

public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
open GradedPathHeight.MiddlePencil ShiftedWords ShiftedProbes VerticalNodes CubicReads DepthEight.Accelerated
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 1500000 in
theorem readTwoFrontClock10 (g v a : K) :
    litCell true g (2*g) (v*g) a .clock true false =
      Bivariate.value g v (dataTwo .clock true false false) +
      a * Bivariate.value g v (dataTwo .clock true false true) := by
  norm_num [litCell,signCell,kindWord,orientedTable,table,regular,frontVertical,rearVertical,
    Hybrid.value,trace,oneRead,signedOnly,frontList,rearList,frontMark,dualMark,twiceHop,
    slope,feedCoefficient,model,dataTwo,Bivariate.value,Packing.read,eval]
  ring

set_option maxHeartbeats 1500000 in
theorem readTwoFrontClock11 (g v a : K) :
    litCell true g (2*g) (v*g) a .clock true true =
      Bivariate.value g v (dataTwo .clock true true false) +
      a * Bivariate.value g v (dataTwo .clock true true true) := by
  norm_num [litCell,signCell,kindWord,orientedTable,table,regular,frontVertical,rearVertical,
    Hybrid.value,trace,oneRead,signedOnly,frontList,rearList,frontMark,dualMark,twiceHop,
    slope,feedCoefficient,model,dataTwo,Bivariate.value,Packing.read,eval]
  ring


end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
