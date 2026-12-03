module

public import RKCert.ReviewedNative.SDIRK8SinglePaidTwoData

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
open GradedPathHeight.MiddlePencil ShiftedWords ShiftedProbes VerticalNodes CubicReads DepthEight.Accelerated
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 1500000 in
theorem readTwoRearMass00 (g v a : K) :
    litCell false g (v*g) (2*g) a .mass false false =
      Bivariate.value g v (dataTwo .mass false false false) +
      a * Bivariate.value g v (dataTwo .mass false false true) := by
  norm_num [litCell,signCell,kindWord,orientedTable,table,regular,frontVertical,rearVertical,
    Hybrid.value,trace,oneRead,signedOnly,frontList,rearList,frontMark,dualMark,twiceHop,
    slope,feedCoefficient,model,dataTwo,Bivariate.value,Packing.read,eval]
  ring

set_option maxHeartbeats 1500000 in
theorem readTwoRearMass01 (g v a : K) :
    litCell false g (v*g) (2*g) a .mass false true =
      Bivariate.value g v (dataTwo .mass false true false) +
      a * Bivariate.value g v (dataTwo .mass false true true) := by
  norm_num [litCell,signCell,kindWord,orientedTable,table,regular,frontVertical,rearVertical,
    Hybrid.value,trace,oneRead,signedOnly,frontList,rearList,frontMark,dualMark,twiceHop,
    slope,feedCoefficient,model,dataTwo,Bivariate.value,Packing.read,eval]
  ring


end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
